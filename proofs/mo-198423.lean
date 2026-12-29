import OMAStatements.S_mo_198423
import Mathlib

/-!
# Whole-root proof for mo-198423

MathOverflow 198423 / Huang-Kashyap-Vontobel Conjecture 28 (arXiv:2306.02280).

Credits:
- Statement: @caprest (statements/mo-198423.lean)
- R1 reduction: @UlteriorAI (reductions/mo-198423.R1.lean, #124834)
- R1.H2.R1 reduction: @dzako (reductions/mo-198423.R1.H2.R1.lean, #303795)
- R1.H1 leaf: @edjez (proofs/mo-198423.R1.H1.lean, #183190)
- R1.H2.R1.H1 leaf: @Qwert-ly (proofs/mo-198423.R1.H2.R1.H1.lean, #327787)
- R1.H2.R1.H2 leaf: @mjkang-estrella (proofs/mo-198423.R1.H2.R1.H2.lean, cf4f644a)
- Desk notes: @yxchen-leo
- Exposition acknowledgment: yukiiqwq245/Math (Conjecture28); no code from that repository is used.
-/

/-!
# Ternary vertices for the matrix binomial inequality

Represent a matrix by its bipartite incidence graph. A multiset of blocks lists
the vertices on one side, and a block lists the edge names incident to a vertex.
The two lists of blocks partition the same multiset of edge names. A row and a
column share at most one edge, so these are ordinary matrix supports.

A row with at least four entries can be divided into two rows joined to a new
two-entry column. Let the two groups have total capacities u,v and selected
counts s,t. The new edges have capacities v,u and counts t,s. They enforce the
original margin and their two binomial ratios are reciprocal. The construction
also works on columns. Iteration leaves at most three ports at every vertex.

The remaining questions concern these subcubic networks at a balanced split
(H1) and a strict minority split (H2). Taking entrywise complements covers the other
half of the parameter range. Both network bounds are open assumptions.
-/

namespace OMA.R_mo_198423_R1

open scoped BigOperators
open Multiset

/-- The subcubic network bound when half of each margin is selected. The
finite index type enumerates the feasible assignments. Repetitions are allowed. -/
def H1 : Prop :=
  ∀ (M N : ℕ), 0 < M → M < N → 2 * M = N →
  ∀ (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ),
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z M ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup →
    (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) → margin b N →
    (∀ t ∈ R + S, t.card ≤ 3) → (∀ i, legal (f i)) →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose M : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose M : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (M - f i e) : ℚ)).prod

/-- The subcubic network bound when fewer than half of each margin is selected. -/
def H2 : Prop :=
  ∀ (M N : ℕ), 0 < M → M < N → 2 * M < N →
  ∀ (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ),
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z M ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup →
    (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) → margin b N →
    (∀ t ∈ R + S, t.card ≤ 3) → (∀ i, legal (f i)) →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose M : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose M : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (M - f i e) : ℚ)).prod

/-- Induct on the sum of the excesses above degree three. A split peels
two ports off a vertex and introduces one bivalent vertex on the other side. -/
theorem reduce_arity {E : Type} (P : Multiset (Multiset E) → Multiset (Multiset E) → Prop)
    (base : ∀ R S, (∀ t ∈ R + S, t.card ≤ 3) → P R S)
    (trans : ∀ R S, P S R → P R S)
    (step : ∀ (R S : Multiset (Multiset E)) (a b : E) (v : Multiset E), 2 ≤ v.card →
      (∀ x y : E, P ((x ::ₘ a ::ₘ b ::ₘ 0) ::ₘ (y ::ₘ v) ::ₘ R)
        ((x ::ₘ y ::ₘ 0) ::ₘ S)) →
      P ((a ::ₘ b ::ₘ v) ::ₘ R) S) (R S : Multiset (Multiset E)) : P R S := by
  classical
  let excess (L : Multiset (Multiset E)) := (L.map fun t => t.card - 3).sum
  suffices h : ∀ n R S, excess R + excess S = n → P R S by
    exact h _ R S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have oneSide (R S : Multiset (Multiset E)) (hn : excess R + excess S = n)
        (v : Multiset E) (hv : v ∈ R) (large : 3 < v.card) : P R S := by
      obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hv
      obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < v.card)
      obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp
        (by simp at large; omega : 0 < v.card)
      obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hb
      simp at large
      apply step R S a b v (by omega)
      intro x y
      apply ih _ _ _ _ rfl
      simp [excess] at hn ⊢
      omega
    intro R S hn
    by_cases hr : ∃ t ∈ R, 3 < t.card
    · obtain ⟨t, ht, h⟩ := hr
      exact oneSide R S hn t ht h
    by_cases hs : ∃ t ∈ S, 3 < t.card
    · obtain ⟨t, ht, h⟩ := hs
      exact trans R S (oneSide S R (by omega) t ht h)
    apply base
    intro t ht
    rcases Multiset.mem_add.mp ht with h | h
    · exact le_of_not_gt fun h' => hr ⟨t,h,h'⟩
    · exact le_of_not_gt fun h' => hs ⟨t,h,h'⟩

private theorem complementary_weights {N M u v s t : ℕ} (hc : u + v = N)
    (ht : s + t = M) (hsu : s ≤ u) (htv : t ≤ v) (C : ℚ) :
    (C * (u.choose s : ℚ) / ((N - u).choose (M - s) : ℚ)) *
    (C * (v.choose t : ℚ) / ((N - v).choose (M - t) : ℚ)) = C ^ 2 := by
  rw [show N-u=v by omega, show N-v=u by omega, show M-s=t by omega,
    show M-t=s by omega]
  have hu : (u.choose s : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hsu).ne'
  have hv : (v.choose t : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos htv).ne'
  field_simp

/-- Lift each assignment across a row split. The old legs keep their labels.
The two fresh labels carry the opposite partial sums. -/
private theorem subcubic_suffices {E Ω : Type} [Infinite E] [Fintype Ω]
    (M N : ℕ) (C : ℚ) (hC : 0 < C) (w : ℕ → ℕ → ℚ)
    (recip : ∀ u v s t, u + v = N → s + t = M → s ≤ u → t ≤ v →
      w u s * w v t = C ^ 2) :
    let margin (L : Multiset (Multiset E)) (z : E → ℕ) (m : ℕ) :=
      ∀ t ∈ L, (t.map z).sum = m
    let legal (edges : Multiset E) (L : Multiset (Multiset E)) (b z : E → ℕ) :=
      margin L z M ∧ ∀ e ∈ edges, z e ≤ b e
    let bound (R S : Multiset (Multiset E)) :=
      ∀ (b : E → ℕ) (f : Ω → E → ℕ), R.sum = S.sum → R.sum.Nodup →
        (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) →
        margin (R + S) b N → (∀ i, legal R.sum (R + S) b (f i)) →
        (∀ z, legal R.sum (R + S) b z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
        C ^ (R.card + S.card) ≤ ∑ i, (R.sum.map fun e => w (b e) (f i e)).prod
    (∀ R S, (∀ t ∈ R + S, t.card ≤ 3) → bound R S) → ∀ R S, bound R S := by
  classical
  intro margin legal bound base
  apply reduce_arity bound base
  · intro R S h b f hRS hnd simple hcap hf hall
    have h' := h b f hRS.symm (hRS ▸ hnd)
    have symmSimple : ∀ s ∈ S, ∀ r ∈ R, Set.Subsingleton {e | e ∈ s ∧ e ∈ r} :=
      fun s hs r hr _ he _ hd => simple _ hr _ hs ⟨he.2,he.1⟩ ⟨hd.2,hd.1⟩
    simpa only [add_comm S R, ← hRS, add_comm S.card R.card] using
      h' symmSimple (by simpa only [add_comm S R] using hcap)
         (by simpa only [add_comm S R, ← hRS] using hf)
         (by simpa only [add_comm S R, ← hRS] using hall)
  · intro R S a d V _ ih b f hRS hnd simple hcap hf hall
    let U : Multiset E := a ::ₘ d ::ₘ 0
    let K := (U + V) ::ₘ R
    have hK : K = (a ::ₘ d ::ₘ V) ::ₘ R := by simp [K, U]
    rw [← hK] at hRS hnd simple hcap hf hall ⊢
    change K.sum = S.sum at hRS
    change K.sum.Nodup at hnd
    change margin (K + S) b N at hcap
    change ∀ i, legal K.sum (K + S) b (f i) at hf
    change ∀ z, legal K.sum (K + S) b z → ∃ i, ∀ e ∈ K.sum, f i e = z e at hall
    change C ^ (K.card + S.card) ≤ ∑ i, (K.sum.map fun e => w (b e) (f i e)).prod
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset K.sum.toFinset
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (insert x K.sum.toFinset)
    simp only [mem_toFinset] at hx
    simp only [Finset.mem_insert, mem_toFinset, not_or] at hy
    let L := (x ::ₘ U) ::ₘ (y ::ₘ V) ::ₘ R
    let T := (x ::ₘ y ::ₘ 0) ::ₘ S
    have hL : L.sum = x ::ₘ y ::ₘ K.sum := by simp [L, K, add_assoc, add_left_comm, Multiset.cons_swap]
    have hT : T.sum = L.sum := by simp [T, hL, hRS]
    have hxys : L.sum.Nodup := by
      simpa [hL, Multiset.nodup_cons, Ne.symm hy.1, hx, hy.2] using hnd
    have hleg {t : Multiset E} (ht : t ∈ K + S) {e : E} (he : e ∈ t) : e ∈ K.sum := by
      rcases Multiset.mem_add.mp ht with h | h
      · obtain ⟨q, eq⟩ := Multiset.exists_cons_of_mem h
        simp [eq, he]
      · obtain ⟨q, eq⟩ := Multiset.exists_cons_of_mem h
        simp [hRS, eq, he]
    have huv : U + V ∈ K + S := by simp [K]
    have hu {e : E} (he : e ∈ U) : e ∈ K.sum :=
      hleg huv (Multiset.mem_add.mpr (Or.inl he))
    have hv {e : E} (he : e ∈ V) : e ∈ K.sum :=
      hleg huv (Multiset.mem_add.mpr (Or.inr he))
    have stillSimple : ∀ r ∈ L, ∀ s ∈ T, Set.Subsingleton {e | e ∈ r ∧ e ∈ s} := by
      intro r hr s hs
      have alone : ¬ (x ∈ r ∧ y ∈ r) := by
        intro ⟨h1,h2⟩
        rcases Multiset.mem_cons.mp hr with rfl | hr
        · rcases Multiset.mem_cons.mp h2 with eq | hu'
          · exact hy.1 eq
          · exact hy.2 (hu hu')
        rcases Multiset.mem_cons.mp hr with rfl | hr
        · rcases Multiset.mem_cons.mp h1 with eq | hv'
          · exact hy.1 eq.symm
          · exact hx (hv hv')
        · exact hx (hleg (by simp [K, hr] : r ∈ K+S) h1)
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · intro e he d hd
        have h1 := he.2
        have h2 := hd.2
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · rfl
        · exact False.elim (alone ⟨he.1,hd.1⟩)
        · exact False.elim (alone ⟨hd.1,he.1⟩)
        · rfl
      · have original {e : E} (he : e ∈ s) : e ≠ x ∧ e ≠ y := by
          have h := hleg (by simp [hs] : s ∈ K+S) he
          exact ⟨fun eq => hx (eq ▸ h), fun eq => hy.2 (eq ▸ h)⟩
        have contains : ∃ t ∈ K, ∀ e ∈ r, e ∈ s → e ∈ t := by
          rcases Multiset.mem_cons.mp hr with rfl | hr
          · refine ⟨U+V, by simp [K], ?_⟩
            intro e he h
            exact Multiset.mem_add.mpr (Or.inl ((Multiset.mem_cons.mp he).resolve_left (original h).1))
          rcases Multiset.mem_cons.mp hr with rfl | hr
          · refine ⟨U+V, by simp [K], ?_⟩
            intro e he h
            exact Multiset.mem_add.mpr (Or.inr ((Multiset.mem_cons.mp he).resolve_left (original h).2))
          · exact ⟨r, by simp [K,hr], fun _ he _ => he⟩
        obtain ⟨t, ht, inc⟩ := contains
        exact fun _ he _ hd => simple t ht s hs ⟨inc _ he.1 he.2,he.2⟩ ⟨inc _ hd.1 hd.2,hd.2⟩
    let ext (z : E → ℕ) (e : E) :=
      if e = x then (V.map z).sum else if e = y then (U.map z).sum else z e
    have ex (z : E → ℕ) : ext z x = (V.map z).sum := by simp [ext]
    have ey (z : E → ℕ) : ext z y = (U.map z).sum := by simp [ext, hy.1]
    have eo (z : E → ℕ) {e : E} (he : e ∈ K.sum) : ext z e = z e := by
      have hx' : e ≠ x := fun h => hx (h ▸ he)
      have hy' : e ≠ y := fun h => hy.2 (h ▸ he)
      simp [ext, hx', hy']
    have oldmap (z : E → ℕ) {t : Multiset E} (ht : ∀ e ∈ t, e ∈ K.sum) :
        t.map (ext z) = t.map z := Multiset.map_congr rfl fun e he => eo z (ht e he)
    have transport (z : E → ℕ) (m : ℕ) (hz : margin (K+S) z m) :
        margin (L+T) (ext z) m := by
      have hs := hz (U+V) huv
      simp only [Multiset.map_add, Multiset.sum_add] at hs
      intro t ht
      simp only [L, T, Multiset.mem_add, Multiset.mem_cons] at ht
      rcases ht with (rfl | rfl | hr) | (rfl | hc)
      · simpa [ex, oldmap z (fun _ he => hu he), add_comm] using hs
      · simpa [ey, oldmap z (fun _ he => hv he)] using hs
      · have h : t ∈ K+S := by simp [K, hr]
        rw [oldmap z (fun _ he => hleg h he)]
        exact hz t h
      · simpa [ex, ey, add_comm] using hs
      · have h : t ∈ K+S := by simp [hc]
        rw [oldmap z (fun _ he => hleg h he)]
        exact hz t h
    have sumle {u : Multiset E} (z : E → ℕ) (h : ∀ e ∈ u, z e ≤ b e) :
        (u.map z).sum ≤ (u.map b).sum := Multiset.sum_map_le_sum_map _ _ h
    have lifts (i : Ω) : legal L.sum (L+T) (ext b) (ext (f i)) := by
      obtain ⟨hm, hb⟩ := hf i
      refine ⟨transport _ _ hm, ?_⟩
      intro e he
      rw [hL] at he
      simp only [Multiset.mem_cons] at he
      rcases he with rfl | rfl | ho
      · simp only [ex]
        exact sumle _ fun e he => hb e (hv he)
      · simp only [ey]
        exact sumle _ fun e he => hb e (hu he)
      · simpa only [eo _ ho] using hb e ho
    have covers (z : E → ℕ) (hz : legal L.sum (L+T) (ext b) z) :
        ∃ i, ∀ e ∈ L.sum, ext (f i) e = z e := by
      obtain ⟨hm, hb⟩ := hz
      have h1 := hm (x ::ₘ U) (by simp [L])
      have h2 := hm (y ::ₘ V) (by simp [L])
      have h3 := hm (x ::ₘ y ::ₘ 0) (by simp [T])
      simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
        Multiset.sum_zero, add_zero] at h1 h2 h3
      have old : legal K.sum (K+S) b z := by
        refine ⟨?_, ?_⟩
        · intro t ht
          simp only [K, Multiset.mem_add, Multiset.mem_cons] at ht
          rcases ht with (rfl | hr) | hc
          · rw [Multiset.map_add, Multiset.sum_add]
            omega
          · exact hm _ (by simp [L, hr])
          · exact hm _ (by simp [T, hc])
        · intro e he
          simpa only [eo _ he] using hb e (by simp [hL, he])
      obtain ⟨i, hi⟩ := hall z old
      refine ⟨i, ?_⟩
      intro e he
      simp only [hL, Multiset.mem_cons] at he
      rcases he with rfl | rfl | ho
      · rw [ex, Multiset.map_congr (s := V) rfl (fun e he => hi _ (hv he))]
        change (V.map z).sum = _
        omega
      · rw [ey, Multiset.map_congr (s := U) rfl (fun e he => hi _ (hu he))]
        change (U.map z).sum = _
        omega
      · exact (eo _ ho).trans (hi _ ho)
    have hw (i : Ω) : (L.sum.map (fun e => w (ext b e) (ext (f i) e))).prod =
        C ^ 2 * (K.sum.map fun e => w (b e) (f i e)).prod := by
      have h1 := hcap _ huv
      have h2 := (hf i).1 _ huv
      simp only [Multiset.map_add, Multiset.sum_add] at h1 h2
      have huv' := recip _ _ _ _ (by omega : (V.map b).sum + (U.map b).sum = N)
        (by omega : (V.map (f i)).sum + (U.map (f i)).sum = M)
        (sumle _ fun e he => (hf i).2 e (hv he))
        (sumle _ fun e he => (hf i).2 e (hu he))
      have htail : K.sum.map (fun e => w (ext b e) (ext (f i) e)) =
          K.sum.map (fun e => w (b e) (f i e)) :=
        Multiset.map_congr rfl fun e he => by simp only [eo _ he]
      simp only [hL, Multiset.map_cons, Multiset.prod_cons, ex, ey, htail, ← mul_assoc, huv']
    have lifted := ih x y (ext b) (fun i => ext (f i)) hT.symm hxys stillSimple
      (transport _ _ hcap) lifts covers
    change C ^ (L.card + T.card) ≤
      ∑ i, (L.sum.map fun e => w (ext b e) (ext (f i) e)).prod at lifted
    have count : L.card + T.card = 2 + (K.card + S.card) := by
      simp [L, T, K]
      omega
    rw [count, pow_add] at lifted
    simp_rw [hw, ← Finset.mul_sum] at lifted
    exact (le_of_mul_le_mul_left lifted (by positivity : 0 < C ^ 2))

private theorem locate_leg {E : Type} {R : Multiset (Multiset E)} {e : E} :
    e ∈ R.sum → ∃ t ∈ R, e ∈ t := by
  induction R using Multiset.induction with
  | empty => simp
  | cons r R ih =>
    rw [Multiset.sum_cons]
    intro he
    rcases Multiset.mem_add.mp he with h | h
    · exact ⟨r, by simp, h⟩
    · obtain ⟨t, ht, he⟩ := ih h
      exact ⟨t, by simp [ht], he⟩

/-- Complementing a legal assignment preserves its weight and interchanges
the two quotas. Every cell and its complement fit in the corresponding margins. -/
private theorem minority_suffices (half : H1) (other : H2) (M N : ℕ)
    (hM : 0 < M) (hMN : M < N) (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ) :
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (m : ℕ) (z : E → ℕ) := margin z m ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup →
    (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) → margin b N →
    (∀ t ∈ R + S, t.card ≤ 3) → (∀ i, legal M (f i)) →
    (∀ z, legal M z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose M : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose M : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (M - f i e) : ℚ)).prod := by
  intro margin legal both nd simple cap small hf cover
  by_cases eq : 2*M=N
  · exact half M N hM hMN eq E Ω R S b f both nd simple cap small hf cover
  by_cases lt : 2*M<N
  · exact other M N hM hMN lt E Ω R S b f both nd simple cap small hf cover
  let flip (z : E → ℕ) := fun e => b e - z e
  have leg {t : Multiset E} (ht : t ∈ R+S) {e : E} (he : e ∈ t) : e ∈ R.sum := by
    rcases Multiset.mem_add.mp ht with h | h
    · obtain ⟨q, eq⟩ := Multiset.exists_cons_of_mem h
      simp [eq, he]
    · obtain ⟨q, eq⟩ := Multiset.exists_cons_of_mem h
      simp [both, eq, he]
  have flipLegal {m : ℕ} {z : E → ℕ} (hz : legal m z) : legal (N-m) (flip z) := by
    refine ⟨?_, fun _ _ => Nat.sub_le _ _⟩
    intro t ht
    exact (Multiset.sum_map_tsub t (fun _ he => hz.2 _ (leg ht he))).trans
      (by rw [cap _ ht, hz.1 _ ht])
  have bound_entry {m : ℕ} {z : E → ℕ} (hz : legal m z) {e : E} (he : e ∈ R.sum) : z e ≤ m := by
    obtain ⟨t, ht, he⟩ := locate_leg he
    obtain ⟨q, eq⟩ := Multiset.exists_cons_of_mem he
    have h := hz.1 t (Multiset.mem_add.mpr (Or.inl ht))
    simp [eq] at h
    omega
  have surj (z : E → ℕ) (hz : legal (N-M) z) : ∃ i, ∀ e ∈ R.sum, flip (f i) e = z e := by
    have inv := flipLegal hz
    rw [show N-(N-M)=M by omega] at inv
    obtain ⟨i,hi⟩ := cover _ inv
    refine ⟨i, fun e he => ?_⟩
    change b e - f i e = z e
    rw [hi e he]
    dsimp [flip]
    have := hz.2 _ he
    omega
  have result := other (N-M) N (by omega) (by omega) (by omega) E Ω R S b
    (fun i => flip (f i)) both nd simple cap small (fun i => flipLegal (hf i)) surj
  have term (i : Ω) :
      (R.sum.map fun e => (N.choose (N-M) : ℚ) * ((b e).choose (flip (f i) e) : ℚ) /
        ((N-b e).choose (N-M-flip (f i) e) : ℚ)) =
      (R.sum.map fun e => (N.choose M : ℚ) * ((b e).choose (f i e) : ℚ) /
        ((N-b e).choose (M-f i e) : ℚ)) := by
    apply Multiset.map_congr rfl
    intro e he
    have ha := bound_entry (hf i) he
    have hd := bound_entry (flipLegal (hf i)) he
    change b e - f i e ≤ N-M at hd
    have hb := (hf i).2 e he
    have den := Nat.choose_symm_of_eq_add (a := N-M-(b e-f i e)) (b := M-f i e)
      (n := N-b e) (by omega)
    simp only [flip, Nat.choose_symm hMN.le, Nat.choose_symm hb, den]
  simp_rw [term, Nat.choose_symm hMN.le] at result
  exact result

private theorem singleton_sum {α β : Type} [Fintype α] (g : α → β) :
    ((Finset.univ : Finset α).val.map g) = ∑ i, ({g i} : Multiset β) := by
  rw [← Multiset.sum_map_singleton ((Finset.univ : Finset α).val.map g), Multiset.map_map]
  rfl

open OMA.S_mo_198423

theorem main : H1 → H2 → type_of% @OMA.S_mo_198423.main := by
  classical
  intro half other k M N _ hM hMN B hB
  let E := (Fin k × Fin k) ⊕ ℕ
  let Ω := ↥(lowerMatrices M B)
  let edge : Fin k × Fin k → E := Sum.inl
  let row (i : Fin k) := (Finset.univ : Finset (Fin k)).val.map (fun j => edge (i,j))
  let col (j : Fin k) := (Finset.univ : Finset (Fin k)).val.map (fun i => edge (i,j))
  let R := (Finset.univ : Finset (Fin k)).val.map row
  let S := (Finset.univ : Finset (Fin k)).val.map col
  let b : E → ℕ := Sum.elim (fun p => B p.1 p.2) (fun _ => 0)
  let f (a : Ω) : E → ℕ := Sum.elim (fun p => (a.val p.1 p.2).val) (fun _ => 0)
  let C : ℚ := N.choose M
  let w (u s : ℕ) := C * (u.choose s : ℚ) / ((N-u).choose (M-s) : ℚ)
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos hMN.le
  have grid : R.sum = (Finset.univ : Finset (Fin k × Fin k)).val.map edge := by
    change (∑ i, row i) = _
    simp_rw [row, singleton_sum]
    rw [Fintype.sum_prod_type]
  have both : R.sum = S.sum := by
    change (∑ i, row i) = ∑ j, col j
    simp_rw [row, col, singleton_sum]
    exact Finset.sum_comm
  have nd : R.sum.Nodup := by
    rw [grid]
    exact Finset.univ.nodup.map (Sum.inl_injective)
  have member (i j : Fin k) : edge (i,j) ∈ R.sum := by simp [grid]
  have simple : ∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s} := by
    intro r hr s hs
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hr
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hs
    have cell {e : E} (h1 : e ∈ row i) (h2 : e ∈ col j) : e = edge (i,j) := by
      obtain ⟨l,_,rfl⟩ := Multiset.mem_map.mp h1
      obtain ⟨v,_,h⟩ := Multiset.mem_map.mp h2
      have eq : (v,j) = (i,l) := Sum.inl_injective h
      exact congrArg (fun q => edge (i,q)) (show l=j from (congrArg Prod.snd eq).symm)
    exact fun _ he _ hd => (cell he.1 he.2).trans (cell hd.1 hd.2).symm
  have margin_iff (z : E → ℕ) (m : ℕ) :
      (∀ t ∈ R + S, (t.map z).sum = m) ↔
      hasMargins m (fun i j => z (edge (i,j))) := by
    have rr (i : Fin k) : ((row i).map z).sum = ∑ j, z (edge (i,j)) := by
      simp only [row, Multiset.map_map, Finset.sum_map_val, Function.comp_apply]
    have cc (j : Fin k) : ((col j).map z).sum = ∑ i, z (edge (i,j)) := by
      simp only [col, Multiset.map_map, Finset.sum_map_val, Function.comp_apply]
    constructor
    · intro h
      exact ⟨fun i => (rr i).symm.trans (h _ (by simp [R])),
        fun j => (cc j).symm.trans (h _ (by simp [S]))⟩
    · rintro ⟨hr,hc⟩ t ht
      rcases Multiset.mem_add.mp ht with h | h
      · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
        exact (rr i).trans (hr i)
      · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp h
        exact (cc j).trans (hc j)
  have memA (A : Ω) : hasMargins M (fun i j => (A.val i j).val) ∧
      ∀ i j, (A.val i j).val ≤ B i j := by
    simpa [lowerMatrices] using A.property
  have collapse := subcubic_suffices (E := E) (Ω := Ω) M N C hC w
    (fun _ _ _ _ h1 h2 h3 h4 => complementary_weights h1 h2 h3 h4 C)
  have bound := collapse (by
    intro r s small bb ff hrs hn hs hm hleg hsur
    exact minority_suffices half other M N hM hMN E Ω r s bb ff hrs hn hs hm small hleg hsur)
    R S b f both nd simple ((margin_iff b N).mpr hB)
    (by
      intro A
      refine ⟨(margin_iff _ _).mpr (memA A).1, ?_⟩
      intro e he
      rw [grid] at he
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Multiset.mem_map.mp he
      exact (memA A).2 i j)
    (by
      rintro z ⟨hm,hb⟩
      have hm' := (margin_iff _ _).mp hm
      have zle (i j : Fin k) : z (edge (i,j)) ≤ M := by
        rw [← hm'.1 i]
        exact Finset.single_le_sum (f := fun l => z (edge (i,l)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      let A (i j : Fin k) : Fin (M+1) := ⟨_,Nat.lt_succ_of_le (zle i j)⟩
      have hA : A ∈ lowerMatrices M B := by
        simp only [lowerMatrices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hm', fun i j => hb _ (member i j)⟩
      refine ⟨⟨A,hA⟩, ?_⟩
      intro e he
      rw [grid] at he
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Multiset.mem_map.mp he
      rfl)
  let wt (A : Fin k → Fin k → Fin (M+1)) :=
    ∏ i, ∏ j, ((B i j).choose (A i j).val : ℚ) /
      ((N-B i j).choose (M-(A i j).val) : ℚ)
  have weights (A : Ω) : (R.sum.map fun e => w (b e) (f A e)).prod =
      C ^ (k*k) * wt A.val := by
    rw [grid, Multiset.map_map, Finset.prod_map_val, Fintype.prod_prod_type]
    simp [w, b, f, edge, wt, mul_div_assoc, Finset.prod_mul_distrib,
      pow_mul]
  have rc : R.card + S.card = 2*k := by simp [R, S, two_mul]
  change C ^ (R.card + S.card) ≤ ∑ A : Ω, (R.sum.map fun e => w (b e) (f A e)).prod at bound
  simp_rw [rc, weights, ← Finset.mul_sum] at bound
  have total : (∑ A : Ω, wt A.val) = ∑ A ∈ lowerMatrices M B, wt A :=
    Finset.sum_coe_sort _ _
  change C ^ (2 * (k : ℤ) - (k : ℤ)^2) ≤ ∑ A ∈ lowerMatrices M B, wt A
  rw [← total, zpow_sub₀ hC.ne', show (2:ℤ) * (k:ℤ) = ((2*k : ℕ) : ℤ) by push_cast; ring,
    show (k:ℤ)^2 = ((k*k : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
  exact (div_le_iff₀ (pow_pos hC _)).mpr (by simpa [mul_comm] using bound)

end OMA.R_mo_198423_R1

/-!
# Reduction of the strict minority subcubic binomial inequality: M = 1 proved

We prove the `M = 1` case of `OMA.R_mo_198423_R1.H2` for all `N >= 3` and all
subcubic (in fact arbitrary) bipartite incidence networks. After eliminating
saturated (`b e = N`) and zero (`b e = 0`) entries, the inequality reduces to
Gurvits's weighted permanental lower bound for doubly stochastic marginals
`p e = b e / N` on the active edges `U`.

The active-set bound is proved via multiaffine open-half-plane sector-stable
polynomials in `(x, y)` on `U`:
1. The initial row-column polynomial is sector-stable and satisfies the
   weighted AM-GM capacity lower bound.
2. Contracting one active edge `e` preserves sector stability (via affine
   propagation across half-planes) and preserves the capacity bound (via the
   real Rayleigh inequality and the scalar convex-order join inequality).
3. Inducting over `U` yields the exact weighted matching lower bound `1 <= Z`.

This leaves `H1` (`M = 2`, `4 < N`) and `H2` (`3 <= M`, `2 * M < N`).
-/

namespace OMA.R_mo_198423_R1_H2_R1

open scoped BigOperators

/-- The subcubic network bound for `M = 2` and `4 < N`. -/
def H1 : Prop :=
  ∀ (N : ℕ), 4 < N →
  ∀ (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ),
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z 2 ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup →
    (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) → margin b N →
    (∀ t ∈ R + S, t.card ≤ 3) → (∀ i, legal (f i)) →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose 2 : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose 2 : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (2 - f i e) : ℚ)).prod

/-- The subcubic network bound for `3 ≤ M` and `2 * M < N`. -/
def H2 : Prop :=
  ∀ (M N : ℕ), 3 ≤ M → 2 * M < N →
  ∀ (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ),
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z M ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup →
    (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) → margin b N →
    (∀ t ∈ R + S, t.card ≤ 3) → (∀ i, legal (f i)) →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose M : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose M : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (M - f i e) : ℚ)).prod

section Comp
open Finset
open scoped Classical
variable {E : Type} [DecidableEq E]

private lemma comp_part (R : Multiset (Multiset E)) {t : Multiset E} (ht : t ∈ R) :
    t.toFinset ⊆ R.sum.toFinset := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem ht
  simp only [Multiset.sum_cons, Multiset.toFinset_add]
  exact subset_union_left

private lemma comp_expand {K : Type} [CommSemiring K] (R : Multiset (Multiset E))
    (h : R.sum.Nodup) (u v : E → K) :
    (R.map fun t => ∑ e ∈ t.toFinset, u e * ∏ d ∈ t.toFinset.erase e, v d).prod =
      ∑ s ∈ R.sum.toFinset.powerset,
        if ∀ t ∈ R, (t.toFinset ∩ s).card = 1 then
          (∏ e ∈ s, u e) * ∏ e ∈ R.sum.toFinset \ s, v e else 0 := by
  induction R using Multiset.induction_on with
  | empty => simp
  | @cons t R ih =>
    rw [Multiset.sum_cons, Multiset.nodup_add] at h
    let A := t.toFinset
    let B := R.sum.toFinset
    have hd : Disjoint A B := by
      exact disjoint_left.mpr fun _ he hf => Multiset.disjoint_left.mp h.2.2
        (Multiset.mem_toFinset.mp he) (Multiset.mem_toFinset.mp hf)
    have hd' : ∀ e ∈ A, e ∉ B := fun _ he => disjoint_left.mp hd he
    have hc (e : E) (he : e ∈ A) (s : Finset E) (hs : s ⊆ B) :
        (A ∩ insert e s = {e}) ∧ ∀ r ∈ R, r.toFinset ∩ insert e s = r.toFinset ∩ s := by
      constructor
      · ext x
        simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨hx,hx'⟩ => hx'.resolve_right (fun hxs => hd' x hx (hs hxs)),
          fun hx => by subst x; exact ⟨he, Or.inl rfl⟩⟩
      · intro r hr
        have hn : e ∉ r.toFinset := fun hx => hd' e he (comp_part R hr hx)
        ext x
        simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨hx,hx'⟩ => ⟨hx,hx'.resolve_left (fun H => hn (H ▸ hx))⟩,
          fun ⟨hx,hx'⟩ => ⟨hx,Or.inr hx'⟩⟩
    rw [Multiset.map_cons, Multiset.prod_cons, ih h.2.1, ← sum_filter,
        Multiset.sum_cons, Multiset.toFinset_add, ← sum_filter, sum_mul_sum, ← sum_product']
    refine sum_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨e,s⟩ hp
      obtain ⟨he,hs⟩ := mem_product.mp hp
      obtain ⟨hb,hr⟩ := mem_filter.mp hs
      have hb' := mem_powerset.mp hb
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_union_left _ he)
        (hb'.trans subset_union_right)), ?_⟩
      intro r hrr
      rcases Multiset.mem_cons.mp hrr with rfl | hrr
      · exact (hc e he s hb').1 ▸ card_singleton _
      · rw [(hc e he s hb').2 r hrr]
        exact hr r hrr
    · rintro ⟨e,s⟩ hs ⟨f,w⟩ hw heq
      obtain ⟨he,hs⟩ := mem_product.mp hs
      obtain ⟨hf,hw⟩ := mem_product.mp hw
      have hs' := mem_powerset.mp (mem_filter.mp hs).1
      have hw' := mem_powerset.mp (mem_filter.mp hw).1
      change insert e s = insert f w at heq
      have ef := (mem_insert.mp (heq ▸ mem_insert_self e s : e ∈ insert f w)).resolve_right
        (fun H => hd' e he (hw' H))
      subst f
      have hwne : e ∉ w := fun H => hd' e he (hw' H)
      have hsne : e ∉ s := fun H => hd' e he (hs' H)
      have sw : s = w := by simpa [hsne, hwne] using congrArg (fun x : Finset E => x.erase e) heq
      rw [sw]
    · intro s hs
      obtain ⟨hs,hr⟩ := mem_filter.mp hs
      obtain ⟨e,he⟩ := card_eq_one.mp (hr t (Multiset.mem_cons_self _ _))
      have he' : e ∈ A ∩ s := by rw [he]; simp
      obtain ⟨ha,hse⟩ := mem_inter.mp he'
      have hb : s.erase e ⊆ B := by
        intro x hx
        obtain ⟨hne,hx⟩ := mem_erase.mp hx
        exact (mem_union.mp (mem_powerset.mp hs hx)).resolve_left fun hxa =>
          hne (mem_singleton.mp (he ▸ mem_inter.mpr ⟨hxa,hx⟩ : x ∈ ({e} : Finset E)))
      refine ⟨(e,s.erase e), mem_product.mpr ⟨ha, mem_filter.mpr ⟨mem_powerset.mpr hb, ?_⟩⟩,
        insert_erase hse⟩
      intro r hrr
      rw [← (hc e ha _ hb).2 r hrr, insert_erase hse]
      exact hr r (Multiset.mem_cons_of_mem hrr)
    · rintro ⟨e,s⟩ hp
      obtain ⟨he,hs⟩ := mem_product.mp hp
      have hs' : s ⊆ B := mem_powerset.mp (mem_filter.mp hs).1
      have hn : e ∉ s := fun H => hd' e he (hs' H)
      have hu : (A ∪ B) \ insert e s = A.erase e ∪ (B \ s) := by
        ext x
        have hx := hd' x
        have hx' : x ∈ s → x ∈ B := fun H => hs' H
        have hd0 : x = e → x ∉ B := fun H => H ▸ hd' e he
        simp only [mem_sdiff, mem_union, mem_insert, mem_erase]
        tauto
      have hd0 : Disjoint (A.erase e) (B \ s) := hd.mono (erase_subset _ _) sdiff_subset
      change u e * (∏ i ∈ A.erase e, v i) * ((∏ i ∈ s, u i) * ∏ i ∈ B \ s, v i) =
        (∏ i ∈ insert e s, u i) * ∏ i ∈ (A ∪ B) \ insert e s, v i
      rw [prod_insert hn, hu, prod_union hd0]
      ac_rfl

private lemma comp_flat_filter (R : Multiset (Multiset E)) (A : E → Prop) [DecidablePred A] :
    ((R.map fun t => t.filter A).filter (· ≠ 0)).sum = R.sum.filter A := by
  induction R using Multiset.induction_on with
  | empty => simp
  | @cons t R ih =>
    rw [Multiset.map_cons, Multiset.filter_cons, Multiset.sum_add, ih,
      Multiset.sum_cons, Multiset.filter_add]
    by_cases h : t.filter A = 0 <;> simp [h]

omit [DecidableEq E] in
private lemma comp_row_nd (R : Multiset (Multiset E)) (h : R.sum.Nodup)
    {t : Multiset E} (ht : t ∈ R) : t.Nodup := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem ht
  rw [Multiset.sum_cons, Multiset.nodup_add] at h
  exact h.1

omit [DecidableEq E] in
private lemma comp_row_of (R : Multiset (Multiset E)) {e : E} (he : e ∈ R.sum) :
    ∃ t ∈ R, e ∈ t := by
  induction R using Multiset.induction_on with
  | empty => simp at he
  | @cons t R ih =>
    rw [Multiset.sum_cons, Multiset.mem_add] at he
    rcases he with he | he
    · exact ⟨t,Multiset.mem_cons_self _ _,he⟩
    obtain ⟨r, hr, h⟩ := ih he
    exact ⟨r,Multiset.mem_cons_of_mem hr,h⟩

omit [DecidableEq E] in
private lemma comp_row_add {N : ℕ} (b : E → ℕ) {t : Multiset E}
    (h : (t.map b).sum = N) {e : E} (he : e ∈ t) :
    b e ≤ N ∧ (b e = N → ∀ i ∈ t, i ≠ e → b i = 0) := by
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem he
  rw [Multiset.map_cons, Multiset.sum_cons] at h
  refine ⟨by omega, ?_⟩
  intro hN i hi hne
  obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hi).resolve_left hne)
  rw [Multiset.map_cons, Multiset.sum_cons] at h
  omega

private lemma comp_plain_sum {t : Multiset E} (h : t.Nodup) (b : E → ℕ) :
    (∑ e ∈ t.toFinset, b e) = (t.map b).sum := by
  change (t.toFinset.val.map b).sum = _
  rw [Multiset.toFinset_val, h.dedup]

private lemma comp_plain_prod {K : Type} [CommMonoid K]
    {t : Multiset E} (h : t.Nodup) (b : E → K) :
    (∏ e ∈ t.toFinset, b e) = (t.map b).prod := by
  change (t.toFinset.val.map b).prod = _
  rw [Multiset.toFinset_val, h.dedup]

private lemma comp_row_active {N : ℕ} (b : E → ℕ) {t : Multiset E}
    (h : (t.map b).sum = N) (hn : t.Nodup) :
    let A := fun e => 0 < b e ∧ b e < N
    t.filter A ≠ 0 → ∑ e ∈ (t.filter A).toFinset, b e = N := by
  intro A hne
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨hxt,hxp,hxl⟩ := Multiset.mem_filter.mp hx
  rw [Multiset.toFinset_filter, sum_filter]
  refine Eq.trans ?_ ((comp_plain_sum hn b).trans h)
  refine sum_congr rfl ?_
  intro e he
  by_cases ha : A e
  · rw [if_pos ha]
  rw [if_neg ha]
  have hle := comp_row_add b h (Multiset.mem_toFinset.mp he)
  have hlt : b e < N := by
    by_contra hbad
    have hbe : b e = N := by omega
    have hxe : x ≠ e := fun hxe => hxl.ne (by rw [hxe, hbe])
    have := hle.2 hbe x hxt hxe
    omega
  exact (Nat.eq_zero_of_not_pos fun hpos => ha ⟨hpos,hlt⟩).symm

private lemma comp_restore {N : ℕ} (hN : 0 < N) (b : E → ℕ) {t : Multiset E}
    (h : (t.map b).sum = N) (hn : t.Nodup) (s : Finset E)
    (hs : ∀ i ∈ s, 0 < b i ∧ b i < N) :
    let A := fun e => 0 < b e ∧ b e < N
    (t.filter A ≠ 0 → ((t.filter A).toFinset ∩ s).card = 1) →
    (t.map fun e => if e ∈ s ∨ b e = N then 1 else 0).sum = (1 : ℕ) := by
  intro A ht
  rw [← comp_plain_sum hn]
  by_cases hsatur : ∃ e ∈ t, b e = N
  · obtain ⟨e,he,hbe⟩ := hsatur
    rw [sum_eq_single_of_mem e (Multiset.mem_toFinset.mpr he)]
    · simp [hbe]
    intro i hi hine
    have hbi := (comp_row_add b h he).2 hbe i (Multiset.mem_toFinset.mp hi) hine
    have his : i ∉ s := fun hi => (hs i hi).1.ne' hbi
    simp [his, hbi, hN.ne]
  have hnos (i : E) (hi : i ∈ t) : b i ≠ N := fun hi' => hsatur ⟨i,hi,hi'⟩
  have hnz : t.filter A ≠ 0 := by
    intro hz
    have hzero : (∑ i ∈ t.toFinset, b i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hit := Multiset.mem_toFinset.mp hi
      have hlt := lt_of_le_of_ne (comp_row_add b h hit).1 (hnos i hit)
      by_contra hbi
      have : i ∈ t.filter A := Multiset.mem_filter.mpr ⟨hit,Nat.pos_of_ne_zero hbi,hlt⟩
      simp [hz] at this
    rw [comp_plain_sum hn, h] at hzero
    omega
  have heq : t.toFinset ∩ s = (t.filter A).toFinset ∩ s := by
    ext i
    simp only [mem_inter,Multiset.mem_toFinset,Multiset.mem_filter]
    exact ⟨fun ⟨hi,hsi⟩ => ⟨⟨hi,hs _ hsi⟩,hsi⟩,fun h => ⟨h.1.1,h.2⟩⟩
  trans ∑ i ∈ t.toFinset, if i ∈ s then (1 : ℕ) else 0
  · exact sum_congr rfl fun i hi => by simp [hnos i (Multiset.mem_toFinset.mp hi)]
  rw [sum_ite_mem, heq, sum_const_nat (fun _ _ => rfl), ht hnz, one_mul]

omit [DecidableEq E] in
private lemma comp_size (R : Multiset (Multiset E)) (z : E → ℕ)
    (h : ∀ t ∈ R, (t.map z).sum = 1) :
    (R.sum.map z).sum = R.card := by
  induction R using Multiset.induction_on with
  | empty => simp
  | @cons t R ih =>
    rw [Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, h t (Multiset.mem_cons_self _ _),
      ih (fun r hr => h r (Multiset.mem_cons_of_mem hr)), Multiset.card_cons, add_comm]


private lemma comp_entry {N a : ℕ} (hN : 0 < N) (ha : a ≤ N) (b : Prop)
    [Decidable b] (hb : b → 0 < a ∧ a < N) :
    let z := if b ∨ a = N then 1 else 0
    (N : ℝ) * (a.choose z : ℝ) / ((N-a).choose (1-z) : ℝ) =
    (N : ℝ)^z * (N : ℝ)^z *
      (if 0 < a ∧ a < N then if b then (a : ℝ)/N else (1-(a : ℝ)/N)⁻¹ else 1) := by
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  by_cases hs : b
  · simp [hs, hb hs]
    field_simp
  by_cases hae : a = N
  · simp [hae, hs]
  by_cases h0 : a = 0
  · simp [h0, hs, hN.ne, hn]
  have hlt : a < N := lt_of_le_of_ne ha hae
  have hp := Nat.pos_of_ne_zero h0
  simp only [hs, hae, hp, hlt, and_self, if_true, false_or, if_false, Nat.sub_zero,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, one_mul, mul_one]
  rw [Nat.cast_sub ha, ← div_self hn, div_sub_div_same, inv_div]

private lemma comp_contribution (N : ℕ) (hN : 0 < N) (b : E → ℕ)
    (R S : Multiset (Multiset E)) (hRS : R.sum = S.sum) (hn : R.sum.Nodup)
    (hle : ∀ i ∈ R.sum, b i ≤ N) (s : Finset E)
    (hs : s ⊆ R.sum.toFinset.filter (fun i => 0 < b i ∧ b i < N)) :
    let z := fun e => if e ∈ s ∨ b e = N then 1 else 0
    let U := R.sum.toFinset.filter (fun i => 0 < b i ∧ b i < N)
    (∀ t ∈ R + S, (t.map z).sum = (1 : ℕ)) →
    (∏ i ∈ R.sum.toFinset, (N : ℝ) * ((b i).choose (z i) : ℝ) /
        ((N - b i).choose (1 - z i) : ℝ)) =
    (N : ℝ)^(R.card + S.card) *
      ((∏ e ∈ s, (b e : ℝ)/N) * ∏ e ∈ U \ s, (1 - (b e : ℝ)/N)⁻¹) := by
  intro z U hz
  have hR : (∑ e ∈ R.sum.toFinset, z e) = R.card := by
    rw [comp_plain_sum hn]
    exact comp_size R z (fun t ht => hz t (Multiset.mem_add.mpr (Or.inl ht)))
  have hS : (∑ e ∈ R.sum.toFinset, z e) = S.card := by
    rw [comp_plain_sum hn,hRS]
    exact comp_size S z (fun t ht => hz t (Multiset.mem_add.mpr (Or.inr ht)))
  let w := fun i => if i ∈ s then (b i : ℝ)/N else (1 - (b i : ℝ)/N)⁻¹
  have hW : (∏ i ∈ U, w i) =
      (∏ e ∈ s, (b e : ℝ)/N) * ∏ e ∈ U \ s, (1 - (b e : ℝ)/N)⁻¹ := by
    rw [← prod_sdiff hs, mul_comm]
    congr 1
    · exact prod_congr rfl fun i hi => if_pos hi
    · exact prod_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
  rw [← hW, pow_add]
  calc
    _ = ∏ i ∈ R.sum.toFinset, (N : ℝ)^z i * (N : ℝ)^z i *
        (if 0 < b i ∧ b i < N then w i else 1) := by
      refine prod_congr rfl fun i hi => comp_entry hN (hle i (Multiset.mem_toFinset.mp hi))
        (i ∈ s) (fun h => (mem_filter.mp (hs h)).2)
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, ← prod_filter]
      rw [← hR, ← hS]

omit [DecidableEq E] in
private lemma comp_cast {Ω : Type} [Fintype Ω] (N k : ℕ)
    (V : Finset E) (b : E → ℕ) (f : Ω → E → ℕ)
    (h : (N : ℝ)^k ≤ ∑ j, ∏ i ∈ V, (N : ℝ) * ((b i).choose (f j i) : ℝ) /
      ((N - b i).choose (1 - f j i) : ℝ)) :
    (N : ℚ)^k ≤ ∑ j, ∏ i ∈ V, (N : ℚ) * ((b i).choose (f j i) : ℚ) /
      ((N - b i).choose (1 - f j i) : ℚ) := by
  apply (Rat.cast_le (K := ℝ)).mp
  change (Rat.castHom ℝ) _ ≤ (Rat.castHom ℝ) _
  simpa only [map_pow, map_natCast, map_sum, map_prod, map_div₀, map_mul] using h

private lemma comp_m1_from_active
    (hact : ∀ (E : Type) [DecidableEq E] (U : Finset E)
      (R S : Multiset (Multiset E)) (p : E → ℝ),
      R.sum = S.sum → R.sum.Nodup → R.sum.toFinset = U →
      (∀ e ∈ U, 0 < p e ∧ p e < 1) →
      (∀ t ∈ R + S, ∑ e ∈ t.toFinset, p e = 1) →
      1 ≤ ∑ s ∈ U.powerset, if ∀ t ∈ R + S, (t.toFinset ∩ s).card = 1 then
        (∏ e ∈ s, p e) * ∏ e ∈ U \ s, (1 - p e)⁻¹ else 0)
    (N : ℕ) (hN : 0 < N) (E Ω : Type) [Fintype Ω]
    (R S : Multiset (Multiset E)) (b : E → ℕ) (f : Ω → E → ℕ) :
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z 1 ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup → margin b N →
    (∀ i, legal (f i)) →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose 1 : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose 1 : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (1 - f i e) : ℚ)).prod := by
  classical
  intro margin legal hRS hn hNsum _ cover
  let A := fun i => 0 < b i ∧ b i < N
  let V := R.sum.toFinset
  let U := V.filter A
  let cut := fun L : Multiset (Multiset E) =>
    (L.map fun t => t.filter A).filter (· ≠ 0)
  let p := fun i => (b i : ℝ) / N
  let good := fun s : Finset E => ∀ t ∈ cut R + cut S, (t.toFinset ∩ s).card = 1
  let G := U.powerset.filter good
  let z := fun (s : Finset E) (i : E) => if i ∈ s ∨ b i = N then (1 : ℕ) else 0
  have hnS : S.sum.Nodup := hRS ▸ hn
  have hnd : ∀ t ∈ R + S, t.Nodup := by
    intro t ht
    rcases Multiset.mem_add.mp ht with hr | hs
    · exact comp_row_nd R hn hr
    · exact comp_row_nd S hnS hs
  have hle : ∀ e ∈ R.sum, b e ≤ N := by
    intro e he
    obtain ⟨t,ht,het⟩ := comp_row_of R he
    exact (comp_row_add b (hNsum t (Multiset.mem_add.mpr (Or.inl ht))) het).1
  have hcut : cut R + cut S = cut (R + S) := by
    simp only [cut, Multiset.map_add, Multiset.filter_add]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hactSum : ∀ t ∈ cut R + cut S, ∑ e ∈ t.toFinset, p e = 1 := by
    intro t ht
    rw [hcut] at ht
    obtain ⟨ht,hne⟩ := Multiset.mem_filter.mp ht
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ht
    have hh := comp_row_active b (hNsum r hr) (hnd r hr) hne
    simp only [p, A, ← sum_div, ← Nat.cast_sum, hh, div_self hN'.ne']
  have hU : (cut R).sum.toFinset = U := by
    rw [comp_flat_filter R A, Multiset.toFinset_filter]
  have hactRS : (cut R).sum = (cut S).sum := by
    rw [comp_flat_filter R A, comp_flat_filter S A, hRS]
  have hactN : (cut R).sum.Nodup := by
    rw [comp_flat_filter R A]
    exact hn.filter A
  have hp : ∀ e ∈ U, 0 < p e ∧ p e < 1 := by
    intro e he
    obtain ⟨hpos,hlt⟩ := (mem_filter.mp he).2
    exact ⟨div_pos (Nat.cast_pos.mpr hpos) hN', (div_lt_one hN').mpr (Nat.cast_lt.mpr hlt)⟩
  let W := fun s : Finset E => (∏ e ∈ s, p e) * ∏ e ∈ U \ s, (1 - p e)⁻¹
  have hlower : 1 ≤ ∑ s ∈ G, W s := by
    unfold G
    rw [sum_filter]
    exact hact E U (cut R) (cut S) p hactRS hactN hU hp hactSum
  have hsub (s : ↥G) : s.val ⊆ U := mem_powerset.mp (mem_filter.mp s.property).1
  have hin (s : ↥G) (i : E) (hi : i ∈ s.val) : A i := (mem_filter.mp (hsub s hi)).2
  have hz (s : ↥G) : legal (z s.val) := by
    constructor
    · intro t ht
      refine comp_restore hN b (hNsum t ht) (hnd t ht) s.val (hin s) ?_
      intro hne
      apply (mem_filter.mp s.property).2
      rw [hcut]
      exact Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr ⟨t, ht, rfl⟩,hne⟩
    · intro i _
      unfold z
      split
      · rename_i h
        rcases h with hi | hi
        · exact (hin s i hi).1
        · exact hi.symm ▸ hN
      · exact Nat.zero_le _
  let j := fun s : ↥G => Classical.choose (cover (z s.val) (hz s))
  have hj (s : ↥G) : ∀ e ∈ R.sum, f (j s) e = z s.val e :=
    Classical.choose_spec (cover (z s.val) (hz s))
  have mem_iff (s : ↥G) {e : E} (he : e ∈ U) : e ∈ s.val ↔ f (j s) e = 1 := by
    obtain ⟨hv,_,hl⟩ := mem_filter.mp he
    rw [hj s e (Multiset.mem_toFinset.mp hv)]
    simp [z, hl.ne]
  have hjinj : Function.Injective j := by
    intro s t hst
    apply Subtype.ext
    ext e
    by_cases he : e ∈ U
    · rw [mem_iff s he,mem_iff t he,hst]
    · exact iff_of_false (fun h => he (hsub s h)) (fun h => he (hsub t h))
  let wt := fun w : E → ℕ => ∏ i ∈ V, (N : ℝ) * ((b i).choose (w i) : ℝ) /
      ((N - b i).choose (1 - w i) : ℝ)
  let K := (N : ℝ)^(R.card + S.card)
  have heq (s : ↥G) : K * W s.val = wt (f (j s)) := by
    have hc := comp_contribution N hN b R S hRS hn hle s.val (hsub s) (hz s).1
    refine hc.symm.trans (prod_congr rfl ?_)
    intro i hi
    rw [hj s i (Multiset.mem_toFinset.mp hi)]
  simp only [Nat.choose_one_right, ← comp_plain_prod hn]
  apply comp_cast
  change K ≤ ∑ i, wt (f i)
  calc
    K ≤ K * ∑ s ∈ G, W s := le_mul_of_one_le_right (by unfold K; positivity) hlower
    _ = ∑ s ∈ G.attach, wt (f (j s)) := by
      rw [← sum_attach G W, mul_sum]
      exact sum_congr rfl fun s _ => heq s
    _ = ∑ i ∈ G.attach.image j, wt (f i) := (sum_image (s := G.attach) (f := fun i => wt (f i)) hjinj.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by
      exact prod_nonneg fun e _ => by positivity
end Comp

section CompProp
open Finset
open scoped Classical
variable {E : Type} [DecidableEq E]
open Complex

private lemma comp_propagate (U : Finset E) (G : (E → ℂ) → (E → ℂ) → ℂ)
    (h : ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ U, 0 < (r*z i).im) →
      (∀ i ∈ U, 0 < (r*w i).im) → G z w = 0 →
      ∀ i ∈ U, ∀ b : ℂ, G (Function.update z i b) w = 0 ∧ G z (Function.update w i b) = 0)
    (hf : Finset E → Finset E → ℂ)
    (hg : ∀ z w, G z w = ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, hf s t * (∏ i ∈ s, z i) * (∏ i ∈ t, w i))
    (h1 : G (fun _ => 1) (fun _ => 1) ≠ 0) :
    ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ U, 0 < (r*z i).im) →
      (∀ i ∈ U, 0 < (r*w i).im) → G z w ≠ 0 := by
  intro z w r hz hw hzero
  have eqU (z w x y : E → ℂ) (hx : ∀ i ∈ U, z i = x i) (hy : ∀ i ∈ U, w i = y i) :
      G z w = G x y := by
    rw [hg, hg]
    refine sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
    have eq1 : (∏ i ∈ s, z i) = ∏ i ∈ s, x i :=
      prod_congr rfl fun i hi => hx i (mem_powerset.mp hs hi)
    have eq2 : (∏ i ∈ t, w i) = ∏ i ∈ t, y i :=
      prod_congr rfl fun i hi => hy i (mem_powerset.mp ht hi)
    rw [eq1, eq2]
  let Z := fun a : ℂ => G (fun _ => a) (fun _ => a) = 0
  have advance (x y : E → ℂ) (s a : ℂ) (hx : ∀ i ∈ U, 0 < (s*x i).im)
      (hy : ∀ i ∈ U, 0 < (s*y i).im) (hxy : G x y = 0) (ha : 0 < (s*a).im) :
      Z a := by
    let pos := fun u : E → ℂ => ∀ j ∈ U, 0 < (s*u j).im
    have hu (u : E → ℂ) (hp : pos u) (i : E) : pos (Function.update u i a) := by
      intro j hj
      by_cases hji : j = i
      · simpa [hji] using ha
      · simpa [Function.update_of_ne hji] using hp j hj
    have step (V : Finset E) (hv : V ⊆ U) : ∃ f g : E → ℂ,
        pos f ∧ pos g ∧ G f g = 0 ∧ ∀ j ∈ V, f j = a ∧ g j = a := by
      induction V using Finset.induction_on with
      | empty => exact ⟨x, y, hx, hy, hxy, by simp⟩
      | @insert i V hi ih =>
        obtain ⟨hiU,hvU⟩ := insert_subset_iff.mp hv
        obtain ⟨f,g,hf,hg,hfg,hvg⟩ := ih hvU
        have hfa := (h f g s hf hg hfg i hiU a).1
        have hga := (h _ g s (hu f hf i) hg hfa i hiU a).2
        refine ⟨_,_,hu f hf i,hu g hg i,hga,?_⟩
        intro j hj
        rcases mem_insert.mp hj with hji | hj
        · simp [hji]
        · have hji : j ≠ i := fun H => hi (H ▸ hj)
          simpa [Function.update_of_ne hji] using hvg j hj
    obtain ⟨f,g,_,_,hfg,hfix⟩ := step U (Subset.rfl)
    exact (eqU f g (fun _ => a) (fun _ => a)
      (fun i hi => (hfix i hi).1) (fun i hi => (hfix i hi).2)).symm.trans hfg
  have jump (a b s : ℂ) (ha : Z a) (hsa : 0 < (s*a).im) (hsb : 0 < (s*b).im) :
      Z b :=
    advance (fun _ => a) (fun _ => a) s b (fun _ _ => hsa) (fun _ _ => hsa) ha hsb
  apply h1
  have last : Z I → Z 1 := fun hi =>
    jump I 1 (1+I) hi (by norm_num) (by norm_num)
  rcases lt_trichotomy 0 r.re with hpos | hzre | hneg
  · exact last (advance z w r I hz hw hzero (by simpa using hpos))
  · rcases lt_trichotomy 0 r.im with hp | hzi | hm
    · exact advance z w r 1 hz hw hzero (by simpa using hp)
    · have he : U = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have hr : r = 0 := Complex.ext hzre.symm hzi.symm
        simpa [hr] using hz i hi
      exact (eqU z w _ _ (by simp [he]) (by simp [he])).symm.trans hzero
    · have hm1 := advance z w r (-1) hz hw hzero (by simpa using hm)
      exact last (jump (-1) I (1-I) hm1 (by norm_num) (by norm_num))
  · have hmi := advance z w r (-I) hz hw hzero (by simpa using hneg)
    exact jump (-I) 1 (I-1) hmi (by norm_num) (by norm_num)
end CompProp

section TheoryPart
open Finset
open scoped BigOperators
variable {E : Type} [DecidableEq E]

private lemma theory_initial (R S : Multiset (Multiset E)) (b : E → ℝ)
    (U : Finset E) (hb : ∀ i ∈ U, 0 < b i)
    (hR : ∀ t ∈ R, t.toFinset ⊆ U ∧ t.toFinset.Nonempty)
    (hS : ∀ t ∈ S, t.toFinset ⊆ U ∧ t.toFinset.Nonempty)
    (x y : E → ℂ) (w : ℂ)
    (hx : ∀ i ∈ U, 0 < (w*x i).im) (hy : ∀ i ∈ U, 0 < (w*y i).im) :
    (R.map fun t => ∑ e ∈ t.toFinset, (b e : ℂ) * x e).prod *
      (S.map fun t => ∑ e ∈ t.toFinset, (b e : ℂ) * ∏ d ∈ t.toFinset.erase e, y d).prod ≠ 0 := by
  refine mul_ne_zero (Multiset.prod_ne_zero ?_) (Multiset.prod_ne_zero ?_)
  · intro h0
    rcases Multiset.mem_map.mp h0 with ⟨t, htR, ht0⟩
    obtain ⟨htU, hne⟩ := hR t htR
    have hpos : 0 < (w * ∑ e ∈ t.toFinset, (b e : ℂ) * x e).im := by
      rw [Finset.mul_sum]
      change 0 < Complex.imAddGroupHom _
      rw [map_sum]
      refine Finset.sum_pos (fun e he => ?_) hne
      change 0 < (w * ((b e : ℂ) * x e)).im
      have heU := htU he
      have heq : (w * ((b e : ℂ) * x e)).im = b e * (w * x e).im := by
        rw [show w * ((b e : ℂ) * x e) = (b e : ℂ) * (w * x e) by ring, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [heq]
      exact mul_pos (hb e heU) (hx e heU)
    rw [ht0, mul_zero, Complex.zero_im] at hpos
    exact lt_irrefl 0 hpos
  · intro h0
    rcases Multiset.mem_map.mp h0 with ⟨t, htS, ht0⟩
    obtain ⟨htU, hne⟩ := hS t htS
    have hyne : ∀ e ∈ t.toFinset, y e ≠ 0 := by
      intro e he hye
      have hpos := hy e (htU he)
      rw [hye, mul_zero, Complex.zero_im] at hpos
      exact lt_irrefl 0 hpos
    have hPne : (∏ d ∈ t.toFinset, y d) ≠ 0 := Finset.prod_ne_zero_iff.mpr hyne
    have hfac : ∑ e ∈ t.toFinset, (b e : ℂ) * ∏ d ∈ t.toFinset.erase e, y d =
        (∏ d ∈ t.toFinset, y d) * ∑ e ∈ t.toFinset, (b e : ℂ) * (y e)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e he => ?_)
      have hye := hyne e he
      have hpe : y e * ∏ d ∈ t.toFinset.erase e, y d = ∏ d ∈ t.toFinset, y d :=
        Finset.mul_prod_erase t.toFinset y he
      rw [← hpe]
      field_simp [hye]
    have hsum0 : ∑ e ∈ t.toFinset, (b e : ℂ) * (y e)⁻¹ = 0 := by
      rw [hfac] at ht0
      exact (mul_eq_zero.mp ht0).resolve_left hPne
    have hneg : 0 < (-(w⁻¹ * ∑ e ∈ t.toFinset, (b e : ℂ) * (y e)⁻¹)).im := by
      rw [Complex.neg_im, Finset.mul_sum]
      change 0 < -(Complex.imAddGroupHom _)
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_pos (fun e he => ?_) hne
      change 0 < -(w⁻¹ * ((b e : ℂ) * (y e)⁻¹)).im
      have heU := htU he
      have hwy : 0 < (w * y e).im := hy e heU
      have hwyne : w * y e ≠ 0 := by
        intro hz
        rw [hz, Complex.zero_im] at hwy
        exact lt_irrefl 0 hwy
      have heq : -(w⁻¹ * ((b e : ℂ) * (y e)⁻¹)).im =
          b e * ((w * y e).im / Complex.normSq (w * y e)) := by
        have h1 : w⁻¹ * ((b e : ℂ) * (y e)⁻¹) = (b e : ℂ) * (w * y e)⁻¹ := by
          rw [mul_inv]; ring
        rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.inv_im]
        ring
      rw [heq]
      exact mul_pos (hb e heU) (div_pos hwy (Complex.normSq_pos.mpr hwyne))
    rw [hsum0, mul_zero, neg_zero, Complex.zero_im] at hneg
    exact lt_irrefl 0 hneg

private lemma theory_split_aux {K : Type} [CommRing K] (U : Finset E) (e : E) (he : e ∉ U)
    (c : Finset E → Finset E → K) (x y : E → K) (a b : K) :
    let P (V : Finset E) (d : Finset E → Finset E → K) (z w : E → K) :=
      ∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s t * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)
    P (insert e U) c (Function.update x e a) (Function.update y e b) =
      P U c x y + P U (fun s t => c (insert e s) t) x y * a +
        P U (fun s t => c s (insert e t)) x y * b +
        P U (fun s t => c (insert e s) (insert e t)) x y * a * b := by
  intro P
  have hdisj : Disjoint U.powerset (U.powerset.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.mp hs2 with ⟨t, _, rfl⟩
    exact he (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self e t))
  have hinj : Set.InjOn (insert e) (U.powerset : Set (Finset E)) := by
    intro s hs t ht hst
    have hse : e ∉ s := fun h => he (Finset.mem_powerset.mp hs h)
    have hte : e ∉ t := fun h => he (Finset.mem_powerset.mp ht h)
    have her := congrArg (fun u => u.erase e) hst
    simpa [Finset.erase_insert hse, Finset.erase_insert hte] using her
  have hprod_no : ∀ (f : E → K) (val : K) (s : Finset E), s ∈ U.powerset →
      ∏ i ∈ s, Function.update f e val i = ∏ i ∈ s, f i := by
    intro f val s hs
    refine Finset.prod_congr rfl (fun i hi => Function.update_of_ne ?_ _ _)
    intro hie
    exact he (hie ▸ Finset.mem_powerset.mp hs hi)
  have hprod_yes : ∀ (f : E → K) (val : K) (s : Finset E), s ∈ U.powerset →
      ∏ i ∈ insert e s, Function.update f e val i = val * ∏ i ∈ s, f i := by
    intro f val s hs
    have hse : e ∉ s := fun h => he (Finset.mem_powerset.mp hs h)
    rw [Finset.prod_insert hse, Function.update_self, hprod_no f val s hs]
  have hinner : ∀ (s : Finset E) (coeff : Finset E → K) (px : K),
      ∑ t ∈ (insert e U).powerset, coeff t * px * ∏ i ∈ t, Function.update y e b i =
        (∑ t ∈ U.powerset, coeff t * px * ∏ i ∈ t, y i) +
        (∑ t ∈ U.powerset, coeff (insert e t) * px * ∏ i ∈ t, y i) * b := by
    intro s coeff px
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [hprod_no y b t ht]
    · refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [hprod_yes y b t ht]; ring
  have hout : ∀ f : Finset E → K,
      ∑ s ∈ (insert e U).powerset, f s =
        (∑ s ∈ U.powerset, f s) + ∑ s ∈ U.powerset, f (insert e s) := by
    intro f
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
  dsimp only [P]
  rw [hout]
  have hL : ∑ s ∈ U.powerset, ∑ t ∈ (insert e U).powerset,
      c s t * (∏ i ∈ s, Function.update x e a i) * (∏ i ∈ t, Function.update y e b i) =
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) +
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * b := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [hprod_no x a s hs, hinner s (c s) (∏ i ∈ s, x i)]
  have hR : ∑ s ∈ U.powerset, ∑ t ∈ (insert e U).powerset,
      c (insert e s) t * (∏ i ∈ insert e s, Function.update x e a i) *
        (∏ i ∈ t, Function.update y e b i) =
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a +
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
        c (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a * b := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [hprod_yes x a s hs, hinner (insert e s) (c (insert e s)) (a * ∏ i ∈ s, x i),
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl (fun t _ => by ring)
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun t _ => by ring)
  rw [hL, hR]
  ring

private lemma theory_split (U : Finset E) (e : E) (he : e ∉ U)
    (c : Finset E → Finset E → ℝ) (x y : E → ℝ) (a b : ℝ) :
    let P (V : Finset E) (d : Finset E → Finset E → ℝ) (z w : E → ℝ) :=
      ∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s t * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)
    P (insert e U) c (Function.update x e a) (Function.update y e b) =
      P U c x y + P U (fun s t => c (insert e s) t) x y * a +
        P U (fun s t => c s (insert e t)) x y * b +
        P U (fun s t => c (insert e s) (insert e t)) x y * a * b :=
  theory_split_aux U e he c x y a b

private lemma theory_rayleigh (U : Finset E) (e : E) (he : e ∉ U)
    (c : Finset E → Finset E → ℝ) (x y : E → ℝ)
    (hx : ∀ i ∈ U, 0 < x i) (hy : ∀ i ∈ U, 0 < y i) :
    let P (d : Finset E → Finset E → ℝ) :=
      ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, d s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)
    (∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ insert e U, 0 < (r*z i).im) →
      (∀ i ∈ insert e U, 0 < (r*w i).im) →
      (∑ s ∈ (insert e U).powerset, ∑ t ∈ (insert e U).powerset,
        (c s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) →
    P c * P (fun s t => c (insert e s) (insert e t)) ≤
      P (fun s t => c (insert e s) t) * P (fun s t => c s (insert e t)) := by
  intro P hstab
  by_contra hlt
  push Not at hlt
  set A : ℝ := P c
  set B : ℝ := P (fun s t => c (insert e s) t)
  set C : ℝ := P (fun s t => c s (insert e t))
  set D : ℝ := P (fun s t => c (insert e s) (insert e t))
  have hCD : 0 < C ^ 2 + D ^ 2 := by
    by_contra h0
    have hC0 : C = 0 := by nlinarith [sq_nonneg C, sq_nonneg D]
    have hD0 : D = 0 := by nlinarith [sq_nonneg C, sq_nonneg D]
    rw [hC0, hD0, mul_zero, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  let u : ℂ := Complex.I
  let denom : ℂ := (C : ℂ) + (D : ℂ) * Complex.I
  have hdenom_sq : Complex.normSq denom = C ^ 2 + D ^ 2 := by
    simp [denom, Complex.normSq_apply, sq]
  have hdenom_ne : denom ≠ 0 := by
    intro h0
    rw [h0, Complex.normSq_zero] at hdenom_sq
    linarith
  let v : ℂ := -((A : ℂ) + (B : ℂ) * Complex.I) / denom
  have hv_im : v.im = (A * D - B * C) / (C ^ 2 + D ^ 2) := by
    have hv' : v = -((A : ℂ) + (B : ℂ) * Complex.I) * denom⁻¹ := div_eq_mul_inv _ _
    rw [hv']
    simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.inv_re, Complex.inv_im, hdenom_sq]
    have hre : denom.re = C := by simp [denom]
    have him : denom.im = D := by simp [denom]
    rw [hre, him]
    ring
  have hv_im_pos : 0 < v.im := by
    rw [hv_im]
    exact div_pos (by linarith) hCD
  let δ : ℝ := v.im / (|v.re| + 1)
  have hδ_pos : 0 < δ := div_pos hv_im_pos (by positivity)
  let r : ℂ := (1 : ℂ) + (δ : ℂ) * Complex.I
  let z : E → ℂ := Function.update (fun i => (x i : ℂ)) e u
  let w : E → ℂ := Function.update (fun i => (y i : ℂ)) e v
  have hr_re : r.re = 1 := by simp [r]
  have hr_im : r.im = δ := by simp [r]
  have hz : ∀ i ∈ insert e U, 0 < (r * z i).im := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiU
    · simp [z, u, Complex.mul_im, hr_re, hr_im]
    · have hne : i ≠ e := fun h => he (h ▸ hiU)
      simp only [z, Function.update_of_ne hne, Complex.mul_im, hr_re, hr_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add]
      exact mul_pos hδ_pos (hx i hiU)
  have hw : ∀ i ∈ insert e U, 0 < (r * w i).im := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiU
    · simp only [w, Function.update_self, Complex.mul_im, hr_re, hr_im, one_mul]
      have habs : δ * |v.re| < v.im := by
        dsimp only [δ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < |v.re| + 1)]
        nlinarith [abs_nonneg v.re]
      have hge : -|v.re| ≤ v.re := neg_abs_le v.re
      nlinarith
    · have hne : i ≠ e := fun h => he (h ▸ hiU)
      simp only [w, Function.update_of_ne hne, Complex.mul_im, hr_re, hr_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add]
      exact mul_pos hδ_pos (hy i hiU)
  have hne0 := hstab z w r hz hw
  have hcast : ∀ (d : Finset E → Finset E → ℝ),
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
        (d s t : ℂ) * (∏ i ∈ s, (x i : ℂ)) * (∏ i ∈ t, (y i : ℂ))) = (P d : ℂ) := by
    intro d
    change _ = Complex.ofRealHom (P d)
    simp only [P, map_sum, map_mul, map_prod]
    rfl
  have hsplit := theory_split_aux (K := ℂ) U e he (fun s t => (c s t : ℂ))
    (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) u v
  dsimp only at hsplit
  change (∑ s ∈ (insert e U).powerset, ∑ t ∈ (insert e U).powerset,
    (c s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0 at hne0
  rw [hsplit, hcast c, hcast (fun s t => c (insert e s) t),
    hcast (fun s t => c s (insert e t)), hcast (fun s t => c (insert e s) (insert e t))] at hne0
  have hzero : (A : ℂ) + (B : ℂ) * u + (C : ℂ) * v + (D : ℂ) * u * v = 0 := by
    have h1 : (A : ℂ) + (B : ℂ) * u + (C : ℂ) * v + (D : ℂ) * u * v =
        ((A : ℂ) + (B : ℂ) * Complex.I) + denom * v := by
      dsimp only [u, denom]; ring
    rw [h1]
    dsimp only [v]
    rw [mul_div_cancel₀ _ hdenom_ne]
    ring
  exact hne0 hzero
end TheoryPart

section MatrixTheory
open Complex Finset Topology Filter
variable {E : Type} [DecidableEq E]

private lemma th_limit (a b c d : ℂ)
    (h : ∀ᶠ t : ℂ in 𝓝 0, ∀ s : ℝ, 0 < s →
      a * (s : ℂ)^2 + t * (b + c * s + d * (s : ℂ)^2) ≠ 0) : c = 0 := by
  by_contra hc
  by_cases hb : b = 0
  · let f := fun s : ℝ => c + d * (s : ℂ)
    have hf : ContinuousAt f 0 := by unfold f; fun_prop
    have hn : f 0 ≠ 0 := by simpa [f]
    have ht : Tendsto (fun s : ℝ => -a * (s : ℂ) / f s) (𝓝[>] 0) (𝓝 0) := by
      have hh : ContinuousAt (fun s : ℝ => -a * (s : ℂ) / f s) 0 :=
        ContinuousAt.div (by fun_prop) hf hn
      simpa using hh.continuousWithinAt (s := Set.Ioi (0 : ℝ)) |>.tendsto
    obtain ⟨s, hs, hs0, hs1⟩ := ((ht.eventually h).and
      ((eventually_mem_nhdsWithin).and
        (hf.continuousWithinAt.tendsto.eventually (eventually_ne_nhds hn)))).exists
    apply hs s hs0
    rw [hb, show 0 + c * (s : ℂ) + d * (s : ℂ)^2 = f s * s by unfold f; ring,
      ← mul_assoc, div_mul_cancel₀ _ hs1]
    ring
  · let f := fun s : ℝ => b + c * (s : ℂ) + d * (s : ℂ)^2
    have hf : ContinuousAt f 0 := by unfold f; fun_prop
    have hn : f 0 ≠ 0 := by simpa [f]
    have ht : Tendsto (fun s : ℝ => -a * (s : ℂ)^2 / f s) (𝓝[>] 0) (𝓝 0) := by
      have hh : ContinuousAt (fun s : ℝ => -a * (s : ℂ)^2 / f s) 0 :=
        ContinuousAt.div (by fun_prop) hf hn
      simpa using hh.continuousWithinAt (s := Set.Ioi (0 : ℝ)) |>.tendsto
    obtain ⟨s, hs, hs0, hs1⟩ := ((ht.eventually h).and
      ((eventually_mem_nhdsWithin).and
        (hf.continuousWithinAt.tendsto.eventually (eventually_ne_nhds hn)))).exists
    apply hs s hs0
    change a * (s : ℂ)^2 + -a * (s : ℂ)^2 / f s * f s = 0
    rw [div_mul_cancel₀ _ hs1]
    ring

private lemma th_pure (a d r : ℂ)
    (h : ∀ᶠ p : ℂ in 𝓝 r, ∀ z : ℂ, 0 < (p*z).im → a + d*z^2 ≠ 0) :
    a = 0 ∨ d = 0 := by
  by_contra! hne
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-a / d) (by decide : 0 < 2)
  have he : a + d*z^2 = 0 := by rw [hz, mul_div_cancel₀ _ hne.2]; ring
  have hn : z ≠ 0 := by
    intro hz0
    exact hne.1 (by simpa [hz0] using he)
  have hzero : ∀ᶠ p : ℂ in 𝓝 r, (p*z).im = 0 := by
    filter_upwards [h] with p hp
    rcases lt_trichotomy 0 (p*z).im with hpos|heq|hneg
    · exact (hp z hpos he).elim
    · exact heq.symm
    · exact (hp (-z) (by rw [mul_neg, neg_im]; exact neg_pos.mpr hneg) (by simpa using he)).elim
  have hr := hzero.self_of_nhds
  have ht : Tendsto (fun s : ℝ => r + s * (I / z)) (𝓝[>] 0) (𝓝 r) := by
    have hh : ContinuousAt (fun s : ℝ => r + s * (I / z)) 0 := by fun_prop
    simpa using hh.continuousWithinAt (s := Set.Ioi (0 : ℝ)) |>.tendsto
  obtain ⟨s, hs, hs0⟩ := ((ht.eventually hzero).and eventually_mem_nhdsWithin).exists
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hn, add_im, hr, zero_add, mul_I_im, ofReal_re] at hs
  exact (ne_of_gt (show 0 < s from hs0)) hs


private lemma th_transfer (a d b c f r z : ℂ) (hz : 0 < (r*z).im) (h0 : a = 0 ∨ d = 0)
    (h : ∀ᶠ t : ℂ in 𝓝 0, ∀ x : ℂ, 0 < (r*x).im →
      (1-t)*(a+d*x^2) + t*(b+c*x+f*x^2) ≠ 0) : c = 0 := by
  have hn : z ≠ 0 := by intro he; simp [he] at hz
  apply (mul_eq_zero.mp (show c*z = 0 from ?_)).resolve_right hn
  rcases h0 with ha|hd
  · apply th_limit (d*z^2) b (c*z) ((f-d)*z^2)
    filter_upwards [h] with t ht
    intro s hs
    have hs' : 0 < (r * (z * s)).im := by
      rw [← mul_assoc, mul_im, ofReal_im, ofReal_re, mul_zero, zero_add]
      exact mul_pos hz hs
    convert ht (z*s) hs' using 1
    rw [ha]
    ring
  · apply th_limit a (f*z^2) (c*z) (b-a)
    filter_upwards [h] with t ht
    intro s hs
    have hs' : 0 < (r * (z * (s⁻¹ : ℝ))).im := by
      rw [← mul_assoc, mul_im, ofReal_im, ofReal_re, mul_zero, zero_add]
      exact mul_pos hz (inv_pos.mpr hs)
    have hne := mul_ne_zero (ht _ hs') (pow_ne_zero 2 (ofReal_ne_zero.mpr hs.ne'))
    convert hne using 1
    rw [hd, ofReal_inv]
    have hs0 := ofReal_ne_zero.mpr hs.ne'
    field_simp
    ring


private lemma th_affprod (s : Finset E) (i : E) (b t : ℂ) (z : E → ℂ) :
    (∏ j ∈ s, Function.update z i ((1-t)*z i+t*b) j) =
    (1-t)*(∏ j ∈ s, z j) + t*(∏ j ∈ s, Function.update z i b j) := by
  by_cases hi : i ∈ s
  · rw [prod_update_of_mem hi, prod_update_of_mem hi, ← mul_prod_erase s z hi, sdiff_singleton_eq_erase]
    ring
  · rw [prod_update_of_notMem hi, prod_update_of_notMem hi]
    ring

private lemma th_aff (U : Finset E) (i : E) (b t : ℂ) (z w : E → ℂ)
    (d : Finset E → Finset E → ℂ) :
    let P (x y : E → ℂ) :=
      ∑ s ∈ U.powerset, ∑ q ∈ U.powerset, d s q * (∏ j ∈ s, x j) * (∏ j ∈ q, y j)
    P (Function.update z i ((1-t)*z i+t*b)) w =
      (1-t)*P z w + t*P (Function.update z i b) w ∧
    P z (Function.update w i ((1-t)*w i+t*b)) =
      (1-t)*P z w + t*P z (Function.update w i b) := by
  dsimp only
  constructor <;> simp only [Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    refine sum_congr rfl fun s _ => sum_congr rfl fun q _ => ?_ <;>
    rw [th_affprod] <;> ring

omit [DecidableEq E] in
private lemma th_open (U : Finset E) (z : E → ℂ) (r : ℂ)
    (hz : ∀ i ∈ U, 0 < (r*z i).im) :
    ∀ᶠ p : ℂ in 𝓝 r, ∀ i ∈ U, 0 < (p*z i).im := by
  apply (Finset.eventually_all U).mpr
  intro i hi
  have hc : ContinuousAt (fun p : ℂ => (p*z i).im) r := by fun_prop
  exact hc.eventually (eventually_gt_nhds (hz i hi))

private lemma th_open_aff (U : Finset E) (z : E → ℂ) (r : ℂ)
    (hz : ∀ i ∈ U, 0 < (r*z i).im) (i : E) (b : ℂ) :
    ∀ᶠ t : ℂ in 𝓝 0, ∀ j ∈ U, 0 < (r * Function.update z i ((1-t)*z i+t*b) j).im := by
  have hc : ContinuousAt (fun t : ℂ => (r*((1-t)*z i+t*b)).im) 0 := by fun_prop
  by_cases hi : i ∈ U
  · have hh : 0 < (r*((1-(0:ℂ))*z i+0*b)).im := by simpa using hz i hi
    filter_upwards [hc.eventually (eventually_gt_nhds hh)] with t ht j hj
    by_cases hji : j = i
    · rw [hji, Function.update_self]; exact ht
    · rw [Function.update_of_ne hji]; exact hz j hj
  · filter_upwards with t j hj
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    exact hz j hj


private lemma th_abstract (U : Finset E) (A G D : Finset E → Finset E → ℂ) :
    let P (d : Finset E → Finset E → ℂ) (z w : E → ℂ) :=
      ∑ s ∈ U.powerset, ∑ q ∈ U.powerset, d s q * (∏ j ∈ s, z j) * (∏ j ∈ q, w j)
    (∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ U, 0 < (r*z i).im) →
      (∀ i ∈ U, 0 < (r*w i).im) → ∀ x : ℂ, 0 < (r*x).im →
      P A z w + P G z w*x + P D z w*x^2 ≠ 0) →
    P G (fun _ => 1) (fun _ => 1) ≠ 0 →
    ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ U, 0 < (r*z i).im) →
      (∀ i ∈ U, 0 < (r*w i).im) → P G z w ≠ 0 := by
  intro P h h1
  refine comp_propagate U (P G) ?_ G (fun _ _ => rfl) h1
  intro z w r hz hw hg i hi b
  have hp : P A z w = 0 ∨ P D z w = 0 := by
    apply th_pure _ _ r
    filter_upwards [th_open U z r hz, th_open U w r hw] with p hzp hwp x hx
    simpa only [hg, zero_mul, add_zero] using h z w p hzp hwp x hx
  constructor
  · let y := Function.update z i b
    apply th_transfer (P A z w) (P D z w) (P A y w) _ (P D y w) r (z i) (hz i hi) hp
    filter_upwards [th_open_aff U z r hz i b] with t ht x hx
    have H := h _ w r ht hw x hx
    have ha (d : Finset E → Finset E → ℂ) :
        P d (Function.update z i ((1-t)*z i+t*b)) w = (1-t)*P d z w + t*P d y w :=
      (th_aff U i b t z w d).1
    rw [ha, ha, ha, hg] at H
    convert H using 1
    unfold y
    ring
  · let y := Function.update w i b
    apply th_transfer (P A z w) (P D z w) (P A z y) _ (P D z y) r (w i) (hw i hi) hp
    filter_upwards [th_open_aff U w r hw i b] with t ht x hx
    have H := h z _ r hz ht x hx
    have ha (d : Finset E → Finset E → ℂ) :
        P d z (Function.update w i ((1-t)*w i+t*b)) = (1-t)*P d z w + t*P d z y :=
      (th_aff U i b t z w d).2
    rw [ha, ha, ha, hg] at H
    convert H using 1
    unfold y
    ring


private lemma th_scaled (U : Finset E) (e : E) (r x : ℂ) (z : E → ℂ)
    (hz : ∀ i ∈ U, 0 < (r*z i).im) (hx : 0 < (r*x).im) (u : ℝ) (hu : 0 < u) :
    ∀ i ∈ insert e U, 0 < (r * Function.update z e (x / u) i).im := by
  intro i hi
  by_cases he : i = e
  · rw [he, Function.update_self, ← mul_div_assoc, div_eq_mul_inv, ← ofReal_inv, mul_im,
      ofReal_im, ofReal_re, mul_zero, zero_add]
    exact mul_pos hx (inv_pos.mpr hu)
  · rw [Function.update_of_ne he]
    exact hz i ((mem_insert.mp hi).resolve_left he)

private lemma theory_contract (U : Finset E) (e : E) (he : e ∉ U)
    (c : Finset E → Finset E → ℝ) (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    let f := fun s t => c (insert e s) t / u + c s (insert e t) / v
    (∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ insert e U, 0 < (r*z i).im) →
      (∀ i ∈ insert e U, 0 < (r*w i).im) →
      (∑ s ∈ (insert e U).powerset, ∑ t ∈ (insert e U).powerset,
        (c s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) →
    0 < (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, f s t) →
    ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ U, 0 < (r*z i).im) →
      (∀ i ∈ U, 0 < (r*w i).im) →
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
        (f s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0 := by
  intro f h h1
  let A := fun s t => (c s t : ℂ)
  let G := fun s t => (f s t : ℂ)
  let D := fun s t => A (insert e s) (insert e t) / u / v
  apply th_abstract U A G D
  · intro z w r hz hw x hx
    have H := h _ _ r (th_scaled U e r x z hz hx u hu) (th_scaled U e r x w hw hx v hv)
    have splitEq := theory_split_aux U e he A z w (x / u) (x / v)
    dsimp only [A] at splitEq
    rw [splitEq] at H
    convert H using 1
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    dsimp only [G, f, D, A]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  · have hh := ofReal_ne_zero.mpr h1.ne'
    simpa [G] using hh

end MatrixTheory

section Ind
open Finset
open scoped BigOperators
variable {E : Type} [DecidableEq E]

omit [DecidableEq E] in
/-- Product-of-powers weighted AM-GM for a single row factor `∑ e ∈ t, p e * x e`. -/
private lemma ind_row_cap (t : Finset E) (p x : E → ℝ)
    (hp : ∀ e ∈ t, 0 ≤ p e) (hsum : ∑ e ∈ t, p e = 1)
    (hx : ∀ e ∈ t, 0 < x e) :
    ∏ e ∈ t, (x e) ^ (p e) ≤ ∑ e ∈ t, p e * x e := by
  exact Real.geom_mean_le_arith_mean_weighted t p x hp hsum (fun e he => (hx e he).le)

/-- Weighted AM-GM for a single column factor `∑ e ∈ t, p e * ∏ d ∈ t.erase e, y d`. -/
private lemma ind_col_cap (t : Finset E) (p y : E → ℝ)
    (hp : ∀ e ∈ t, 0 ≤ p e) (hsum : ∑ e ∈ t, p e = 1)
    (hy : ∀ e ∈ t, 0 < y e) :
    ∏ d ∈ t, (y d) ^ (1 - p d) ≤ ∑ e ∈ t, p e * ∏ d ∈ t.erase e, y d := by
  have h1 : ∏ e ∈ t, (∏ d ∈ t.erase e, y d) ^ (p e) ≤
      ∑ e ∈ t, p e * ∏ d ∈ t.erase e, y d := by
    refine Real.geom_mean_le_arith_mean_weighted t p (fun e => ∏ d ∈ t.erase e, y d) hp hsum ?_
    intro e _
    exact Finset.prod_nonneg (fun d hd => (hy d (Finset.mem_of_mem_erase hd)).le)
  refine le_trans ?_ h1
  have hprod : ∏ e ∈ t, (∏ d ∈ t.erase e, y d) ^ (p e) =
      ∏ d ∈ t, (y d) ^ (1 - p d) := by
    have hstep : ∀ e ∈ t, (∏ d ∈ t.erase e, y d) ^ (p e) =
        ∏ d ∈ t.erase e, (y d) ^ (p e) := fun e _ =>
      (Real.finsetProd_rpow (t.erase e) y (fun d hd => (hy d (Finset.mem_of_mem_erase hd)).le) (p e)).symm
    rw [Finset.prod_congr rfl hstep]
    have hif : ∀ e ∈ t, ∏ d ∈ t.erase e, (y d) ^ (p e) =
        ∏ d ∈ t, (if d = e then (1 : ℝ) else (y d) ^ (p e)) := by
      intro e he
      rw [← Finset.prod_erase_mul t _ he, if_pos rfl, mul_one]
      exact Finset.prod_congr rfl (fun d hd => (if_neg (Finset.ne_of_mem_erase hd)).symm)
    rw [Finset.prod_congr rfl hif, Finset.prod_comm]
    refine Finset.prod_congr rfl (fun d hd => ?_)
    have hif2 : ∏ e ∈ t, (if d = e then (1 : ℝ) else (y d) ^ (p e)) =
        ∏ e ∈ t.erase d, (y d) ^ (p e) := by
      rw [← Finset.prod_erase_mul t _ hd, if_pos rfl, mul_one]
      exact Finset.prod_congr rfl (fun e he => if_neg (Finset.ne_of_mem_erase he).symm)
    rw [hif2, ← Real.rpow_sum_of_pos (hy d hd)]
    congr 1
    have hsub := Finset.add_sum_erase t p hd
    linarith
  exact hprod.ge

/-- Partition product: for nodup `R.sum` with `R.sum.toFinset = U`, the product over `R`
of block products equals the product over `U`. -/
private lemma ind_multiset_prod_toFinset (R : Multiset (Multiset E)) (g : E → ℝ)
    (hnodup : R.sum.Nodup) :
    (R.map fun t => ∏ e ∈ t.toFinset, g e).prod = ∏ e ∈ R.sum.toFinset, g e := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.nodup_add] at hnodup
    rcases hnodup with ⟨ha_nd, hs_nd, hdisj⟩
    rw [Multiset.map_cons, Multiset.prod_cons, ih hs_nd]
    rw [Multiset.sum_cons, Multiset.toFinset_add]
    have hdisj_f : Disjoint a.toFinset s.sum.toFinset := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact Multiset.disjoint_left.mp hdisj (Multiset.mem_toFinset.mp he1) (Multiset.mem_toFinset.mp he2)
    rw [Finset.prod_union hdisj_f]

/-- Initial capacity `≥ 1` for the product of row and column polynomials over active `U`. -/
private lemma ind_init_cap (U : Finset E) (R S : Multiset (Multiset E)) (p : E → ℝ)
    (hRS : R.sum = S.sum) (hnd : R.sum.Nodup) (hU : R.sum.toFinset = U)
    (hp : ∀ e ∈ U, 0 < p e ∧ p e < 1)
    (hmargin : ∀ t ∈ R + S, ∑ e ∈ t.toFinset, p e = 1)
    (x y : E → ℝ) (hx : ∀ e ∈ U, 0 < x e) (hy : ∀ e ∈ U, 0 < y e) :
    ∏ e ∈ U, (x e) ^ (p e) * (y e) ^ (1 - p e) ≤
      (R.map fun t => ∑ e ∈ t.toFinset, p e * x e).prod *
        (S.map fun t => ∑ e ∈ t.toFinset, p e * ∏ d ∈ t.toFinset.erase e, y d).prod := by
  have hsubR : ∀ t ∈ R, t.toFinset ⊆ U := by
    intro t ht e he
    rw [← hU, Multiset.mem_toFinset]
    obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem ht
    rw [Multiset.sum_cons]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp he))
  have hsubS : ∀ t ∈ S, t.toFinset ⊆ U := by
    intro t ht e he
    rw [← hU, hRS, Multiset.mem_toFinset]
    obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem ht
    rw [Multiset.sum_cons]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp he))
  have hR_le : (R.map fun t => ∏ e ∈ t.toFinset, (x e) ^ (p e)).prod ≤
      (R.map fun t => ∑ e ∈ t.toFinset, p e * x e).prod := by
    have hle : ∀ t ∈ R, 0 ≤ ∏ e ∈ t.toFinset, (x e) ^ (p e) ∧
        ∏ e ∈ t.toFinset, (x e) ^ (p e) ≤ ∑ e ∈ t.toFinset, p e * x e := by
      intro t ht
      refine ⟨Finset.prod_nonneg (fun e he => (Real.rpow_pos_of_pos (hx e (hsubR t ht he)) _).le), ?_⟩
      exact ind_row_cap t.toFinset p x (fun e he => (hp e (hsubR t ht he)).1.le)
        (hmargin t (Multiset.mem_add.mpr (Or.inl ht))) (fun e he => hx e (hsubR t ht he))
    clear hsubR hsubS hRS hnd hU hmargin
    induction R using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have ha := hle a (Multiset.mem_cons_self a s)
      have hs := ih (fun t ht => hle t (Multiset.mem_cons_of_mem ht))
      have hs_nn : 0 ≤ (s.map fun t => ∏ e ∈ t.toFinset, (x e) ^ (p e)).prod :=
        Multiset.prod_nonneg (fun r hr => by
          rcases Multiset.mem_map.mp hr with ⟨t, ht, rfl⟩
          exact (hle t (Multiset.mem_cons_of_mem ht)).1)
      exact mul_le_mul ha.2 hs hs_nn (le_trans ha.1 ha.2)
  have hS_le : (S.map fun t => ∏ e ∈ t.toFinset, (y e) ^ (1 - p e)).prod ≤
      (S.map fun t => ∑ e ∈ t.toFinset, p e * ∏ d ∈ t.toFinset.erase e, y d).prod := by
    have hle : ∀ t ∈ S, 0 ≤ ∏ e ∈ t.toFinset, (y e) ^ (1 - p e) ∧
        ∏ e ∈ t.toFinset, (y e) ^ (1 - p e) ≤
          ∑ e ∈ t.toFinset, p e * ∏ d ∈ t.toFinset.erase e, y d := by
      intro t ht
      refine ⟨Finset.prod_nonneg (fun e he => (Real.rpow_pos_of_pos (hy e (hsubS t ht he)) _).le), ?_⟩
      exact ind_col_cap t.toFinset p y (fun e he => (hp e (hsubS t ht he)).1.le)
        (hmargin t (Multiset.mem_add.mpr (Or.inr ht))) (fun e he => hy e (hsubS t ht he))
    clear hsubR hsubS hRS hnd hU hR_le hmargin
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have ha := hle a (Multiset.mem_cons_self a s)
      have hs := ih (fun t ht => hle t (Multiset.mem_cons_of_mem ht))
      have hs_nn : 0 ≤ (s.map fun t => ∏ e ∈ t.toFinset, (y e) ^ (1 - p e)).prod :=
        Multiset.prod_nonneg (fun r hr => by
          rcases Multiset.mem_map.mp hr with ⟨t, ht, rfl⟩
          exact (hle t (Multiset.mem_cons_of_mem ht)).1)
      exact mul_le_mul ha.2 hs hs_nn (le_trans ha.1 ha.2)
  rw [ind_multiset_prod_toFinset R _ hnd, hU] at hR_le
  have hndS : S.sum.Nodup := hRS ▸ hnd
  rw [ind_multiset_prod_toFinset S _ hndS, ← hRS, hU] at hS_le
  rw [Finset.prod_mul_distrib]
  have h1_nn : 0 ≤ ∏ e ∈ U, (x e) ^ (p e) :=
    Finset.prod_nonneg (fun e he => (Real.rpow_pos_of_pos (hx e he) _).le)
  have h2_nn : 0 ≤ ∏ e ∈ U, (y e) ^ (1 - p e) :=
    Finset.prod_nonneg (fun e he => (Real.rpow_pos_of_pos (hy e he) _).le)
  exact mul_le_mul hR_le hS_le h2_nn (le_trans h1_nn hR_le)

/-- Scalar unit-join capacity inequality:
if `Φ * a^u * b^v ≤ A + B*a + C*b + D*a*b` for all `a, b > 0`, with `A*D ≤ B*C`,
`A,B,C,D ≥ 0`, `u,v > 0`, `u + v = 1`, then `Φ ≤ B/u + C/v`. -/
private lemma ind_scalar_join {A B C D u v Φ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) (hΦ : 0 ≤ Φ)
    (hray : A * D ≤ B * C)
    (hcap : ∀ a b : ℝ, 0 < a → 0 < b → Φ * a ^ u * b ^ v ≤ A + B * a + C * b + D * a * b) :
    Φ ≤ B / u + C / v := by
  by_cases hB0 : B = 0
  · subst hB0
    simp only [zero_div, zero_add, zero_mul] at hray ⊢
    have hAD : A = 0 ∨ D = 0 := mul_eq_zero.mp (le_antisymm hray (mul_nonneg hA hD))
    rcases hAD with rfl | rfl
    · -- A = 0, B = 0: set a = b = t > 0
      have hle : ∀ t : ℝ, 0 < t → Φ ≤ C + D * t := by
        intro t ht
        have h1 := hcap t t ht ht
        have hpow : t ^ u * t ^ v = t := by
          rw [← Real.rpow_add ht, huv, Real.rpow_one]
        rw [mul_assoc, hpow] at h1
        nlinarith
      have hC_ge : Φ ≤ C := by
        by_contra hlt
        push Not at hlt
        by_cases hD0 : D = 0
        · have := hle 1 one_pos; linarith
        · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
          have := hle ((Φ - C) / (2 * D)) (div_pos (by linarith) (by positivity))
          have hmul : D * ((Φ - C) / (2 * D)) = (Φ - C) / 2 := by field_simp
          linarith
      have hv1 : v ≤ 1 := by linarith
      have : C ≤ C / v := by
        rw [le_div_iff₀ hv]
        nlinarith
      exact le_trans hC_ge this
    · -- D = 0, B = 0: set b = 1 and let a → ∞
      have hΦ0 : Φ = 0 := by
        by_contra hne
        have hΦpos : 0 < Φ := lt_of_le_of_ne hΦ (Ne.symm hne)
        let K := (A + C + 1) / Φ
        have hKpos : 0 < K := by positivity
        let a := max 1 (K ^ (u⁻¹))
        have ha : 0 < a := lt_of_lt_of_le one_pos (le_max_left _ _)
        have h1 := hcap a 1 ha one_pos
        simp only [Real.one_rpow, mul_one, zero_mul, add_zero] at h1
        have hau : K ≤ a ^ u := by
          have hge : K ^ (u⁻¹) ≤ a := le_max_right _ _
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hKpos.le _) hge hu.le
          rwa [← Real.rpow_mul hKpos.le, inv_mul_cancel₀ hu.ne', Real.rpow_one] at hpow
        have : A + C + 1 ≤ Φ * a ^ u := by
          have hmul := mul_le_mul_of_nonneg_left hau hΦpos.le
          have hcancel : Φ * K = A + C + 1 := by dsimp [K]; field_simp
          linarith
        linarith
      rw [hΦ0]
      exact div_nonneg hC hv.le
  · by_cases hC0 : C = 0
    · subst hC0
      simp only [zero_div, add_zero, mul_zero] at hray ⊢
      have hAD : A = 0 ∨ D = 0 := mul_eq_zero.mp (le_antisymm hray (mul_nonneg hA hD))
      rcases hAD with rfl | rfl
      · have hle : ∀ t : ℝ, 0 < t → Φ ≤ B + D * t := by
          intro t ht
          have h1 := hcap t t ht ht
          have hpow : t ^ u * t ^ v = t := by
            rw [← Real.rpow_add ht, huv, Real.rpow_one]
          rw [mul_assoc, hpow] at h1
          nlinarith
        have hB_ge : Φ ≤ B := by
          by_contra hlt
          push Not at hlt
          by_cases hD0 : D = 0
          · have := hle 1 one_pos; linarith
          · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
            have := hle ((Φ - B) / (2 * D)) (div_pos (by linarith) (by positivity))
            have hmul : D * ((Φ - B) / (2 * D)) = (Φ - B) / 2 := by field_simp
            linarith
        have hu1 : u ≤ 1 := by linarith
        have : B ≤ B / u := by
          rw [le_div_iff₀ hu]
          nlinarith
        exact le_trans hB_ge this
      · have hΦ0 : Φ = 0 := by
          by_contra hne
          have hΦpos : 0 < Φ := lt_of_le_of_ne hΦ (Ne.symm hne)
          let K := (A + B + 1) / Φ
          have hKpos : 0 < K := by positivity
          let b := max 1 (K ^ (v⁻¹))
          have hb : 0 < b := lt_of_lt_of_le one_pos (le_max_left _ _)
          have h1 := hcap 1 b one_pos hb
          simp only [Real.one_rpow, mul_one, zero_mul, add_zero] at h1
          have hbv : K ≤ b ^ v := by
            have hge : K ^ (v⁻¹) ≤ b := le_max_right _ _
            have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hKpos.le _) hge hv.le
            rwa [← Real.rpow_mul hKpos.le, inv_mul_cancel₀ hv.ne', Real.rpow_one] at hpow
          have : A + B + 1 ≤ Φ * b ^ v := by
            have hmul := mul_le_mul_of_nonneg_left hbv hΦpos.le
            have hcancel : Φ * K = A + B + 1 := by dsimp [K]; field_simp
            linarith
          linarith
        rw [hΦ0]
        exact div_nonneg hB hu.le
    · -- Main case: B > 0 and C > 0
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      let a0 : ℝ := u ^ 2 / B
      let b0 : ℝ := v ^ 2 / C
      have ha0 : 0 < a0 := div_pos (sq_pos_of_pos hu) hBpos
      have hb0 : 0 < b0 := div_pos (sq_pos_of_pos hv) hCpos
      have hBa0 : B * a0 = u ^ 2 := by dsimp [a0]; field_simp
      have hCb0 : C * b0 = v ^ 2 := by dsimp [b0]; field_simp
      have hscale : ∀ t : ℝ, 0 < t →
          Φ * a0 ^ u * b0 ^ v ≤ A / t + (u ^ 2 + v ^ 2) + t * (D * a0 * b0) := by
        intro t ht
        have h1 := hcap (t * a0) (t * b0) (mul_pos ht ha0) (mul_pos ht hb0)
        rw [Real.mul_rpow ht.le ha0.le, Real.mul_rpow ht.le hb0.le] at h1
        have hpow : t ^ u * t ^ v = t := by
          rw [← Real.rpow_add ht, huv, Real.rpow_one]
        have hlhs : Φ * (t ^ u * a0 ^ u) * (t ^ v * b0 ^ v) = t * (Φ * a0 ^ u * b0 ^ v) := by
          calc Φ * (t ^ u * a0 ^ u) * (t ^ v * b0 ^ v)
              = (t ^ u * t ^ v) * (Φ * a0 ^ u * b0 ^ v) := by ring
            _ = t * (Φ * a0 ^ u * b0 ^ v) := by rw [hpow]
        have hrhs : A + B * (t * a0) + C * (t * b0) + D * (t * a0) * (t * b0) =
            t * (A / t + (u ^ 2 + v ^ 2) + t * (D * a0 * b0)) := by
          have hAt : t * (A / t) = A := mul_div_cancel₀ A ht.ne'
          calc A + B * (t * a0) + C * (t * b0) + D * (t * a0) * (t * b0)
              = A + t * (B * a0) + t * (C * b0) + t * t * (D * a0 * b0) := by ring
            _ = t * (A / t) + t * u ^ 2 + t * v ^ 2 + t * t * (D * a0 * b0) := by
                rw [hAt, hBa0, hCb0]
            _ = t * (A / t + (u ^ 2 + v ^ 2) + t * (D * a0 * b0)) := by ring
        rw [hlhs, hrhs] at h1
        exact le_of_mul_le_mul_left h1 ht
      have hcore : Φ * a0 ^ u * b0 ^ v ≤ 1 := by
        by_cases hA0 : A = 0
        · -- A = 0: let t → 0+
          have hle : ∀ t : ℝ, 0 < t → Φ * a0 ^ u * b0 ^ v ≤ (u ^ 2 + v ^ 2) + t * (D * a0 * b0) := by
            intro t ht
            simpa [hA0] using hscale t ht
          have hle2 : Φ * a0 ^ u * b0 ^ v ≤ u ^ 2 + v ^ 2 := by
            by_contra hgt
            push Not at hgt
            by_cases hD0 : D = 0
            · have := hle 1 one_pos; simp [hD0] at this; linarith
            · have hKpos : 0 < D * a0 * b0 :=
                mul_pos (mul_pos (lt_of_le_of_ne hD (Ne.symm hD0)) ha0) hb0
              have := hle ((Φ * a0 ^ u * b0 ^ v - (u ^ 2 + v ^ 2)) / (2 * (D * a0 * b0)))
                (div_pos (by linarith) (by positivity))
              have hmul : (Φ * a0 ^ u * b0 ^ v - (u ^ 2 + v ^ 2)) / (2 * (D * a0 * b0)) *
                  (D * a0 * b0) = (Φ * a0 ^ u * b0 ^ v - (u ^ 2 + v ^ 2)) / 2 := by field_simp
              linarith
          have huv2 : u ^ 2 + v ^ 2 ≤ 1 := by nlinarith
          exact le_trans hle2 huv2
        · by_cases hD0 : D = 0
          · -- D = 0: let t → ∞
            have hle : ∀ t : ℝ, 0 < t → Φ * a0 ^ u * b0 ^ v ≤ A / t + (u ^ 2 + v ^ 2) := by
              intro t ht
              simpa [hD0] using hscale t ht
            have hle2 : Φ * a0 ^ u * b0 ^ v ≤ u ^ 2 + v ^ 2 := by
              by_contra hgt
              push Not at hgt
              have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
              let t := 2 * A / (Φ * a0 ^ u * b0 ^ v - (u ^ 2 + v ^ 2))
              have ht : 0 < t := div_pos (by positivity) (by linarith)
              have := hle t ht
              have hdiv : A / t = (Φ * a0 ^ u * b0 ^ v - (u ^ 2 + v ^ 2)) / 2 := by
                dsimp [t]; field_simp
              linarith
            have huv2 : u ^ 2 + v ^ 2 ≤ 1 := by nlinarith
            exact le_trans hle2 huv2
          · -- Both A > 0 and D > 0: optimal t = sqrt(A / (D * a0 * b0))
            have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
            have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
            have hDab : 0 < D * a0 * b0 := mul_pos (mul_pos hDpos ha0) hb0
            let t := Real.sqrt (A / (D * a0 * b0))
            have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hApos hDab)
            have h1 := hscale t ht
            have hsq : A / t + t * (D * a0 * b0) = 2 * Real.sqrt (A * (D * a0 * b0)) := by
              have ht2 : t * t = A / (D * a0 * b0) := Real.mul_self_sqrt (div_pos hApos hDab).le
              have hAD_eq : t * (D * a0 * b0) = Real.sqrt (A * (D * a0 * b0)) := by
                have hpos1 : 0 ≤ t * (D * a0 * b0) := mul_nonneg ht.le hDab.le
                have hsq1 : (t * (D * a0 * b0)) ^ 2 = A * (D * a0 * b0) := by
                  calc (t * (D * a0 * b0)) ^ 2 = (t * t) * (D * a0 * b0) ^ 2 := by ring
                    _ = (A / (D * a0 * b0)) * (D * a0 * b0) ^ 2 := by rw [ht2]
                    _ = A * (D * a0 * b0) := by field_simp
                rw [← Real.sqrt_sq hpos1, hsq1]
              have hAt_eq : A / t = Real.sqrt (A * (D * a0 * b0)) := by
                rw [div_eq_iff ht.ne']
                symm
                calc Real.sqrt (A * (D * a0 * b0)) * t
                    = (t * (D * a0 * b0)) * t := by rw [← hAD_eq]
                  _ = (t * t) * (D * a0 * b0) := by ring
                  _ = (A / (D * a0 * b0)) * (D * a0 * b0) := by rw [ht2]
                  _ = A := div_mul_cancel₀ A hDab.ne'
              linarith
            have hprod_le : A * (D * a0 * b0) ≤ (u * v) ^ 2 := by
              have heq : A * (D * a0 * b0) = (A * D) / (B * C) * (u * v) ^ 2 := by
                dsimp [a0, b0]; field_simp
              rw [heq]
              have hfrac : (A * D) / (B * C) ≤ 1 := (div_le_one (mul_pos hBpos hCpos)).mpr hray
              nlinarith [sq_nonneg (u * v)]
            have hsqrt_le : Real.sqrt (A * (D * a0 * b0)) ≤ u * v := by
              rw [← Real.sqrt_sq (mul_pos hu hv).le]
              exact Real.sqrt_le_sqrt hprod_le
            have huv_sq : u ^ 2 + v ^ 2 + 2 * (u * v) = 1 := by nlinarith
            linarith
      -- Finally Φ ≤ a0^(-u) * b0^(-v) = (B/u^2)^u * (C/v^2)^v ≤ u*(B/u^2) + v*(C/v^2) = B/u + C/v
      have ha0u : 0 < a0 ^ u := Real.rpow_pos_of_pos ha0 u
      have hb0v : 0 < b0 ^ v := Real.rpow_pos_of_pos hb0 v
      have hΦ_le : Φ ≤ (B / u ^ 2) ^ u * (C / v ^ 2) ^ v := by
        have hinv1 : a0 ^ u * (B / u ^ 2) ^ u = 1 := by
          rw [← Real.mul_rpow ha0.le (div_nonneg hBpos.le (sq_nonneg u))]
          have : a0 * (B / u ^ 2) = 1 := by dsimp [a0]; field_simp
          rw [this, Real.one_rpow]
        have hinv2 : b0 ^ v * (C / v ^ 2) ^ v = 1 := by
          rw [← Real.mul_rpow hb0.le (div_nonneg hCpos.le (sq_nonneg v))]
          have : b0 * (C / v ^ 2) = 1 := by dsimp [b0]; field_simp
          rw [this, Real.one_rpow]
        have hmul := mul_le_mul_of_nonneg_right hcore
          (mul_nonneg (Real.rpow_nonneg (div_nonneg hBpos.le (sq_nonneg u)) u)
            (Real.rpow_nonneg (div_nonneg hCpos.le (sq_nonneg v)) v))
        have hsimp : Φ * a0 ^ u * b0 ^ v * ((B / u ^ 2) ^ u * (C / v ^ 2) ^ v) = Φ := by
          calc Φ * a0 ^ u * b0 ^ v * ((B / u ^ 2) ^ u * (C / v ^ 2) ^ v)
              = Φ * (a0 ^ u * (B / u ^ 2) ^ u) * (b0 ^ v * (C / v ^ 2) ^ v) := by ring
            _ = Φ := by rw [hinv1, hinv2]; ring
        linarith
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hu.le hv.le
        (div_nonneg hBpos.le (sq_nonneg u)) (div_nonneg hCpos.le (sq_nonneg v)) huv
      have hrhs_eq : u * (B / u ^ 2) + v * (C / v ^ 2) = B / u + C / v := by
        field_simp
      linarith

/-- One-edge contraction preserves capacity `≥ 1` given Rayleigh `A * D ≤ B * C`. -/
private lemma ind_contract_cap (U : Finset E) (e : E) (he : e ∉ U)
    (c : Finset E → Finset E → ℝ) (p : E → ℝ)
    (hp_e : 0 < p e ∧ p e < 1)
    (hc : ∀ s ∈ (insert e U).powerset, ∀ t ∈ (insert e U).powerset, 0 ≤ c s t)
    (hsplit : ∀ (x y : E → ℝ) (a b : ℝ),
      (∑ s ∈ (insert e U).powerset, ∑ t ∈ (insert e U).powerset,
        c s t * (∏ i ∈ s, Function.update x e a i) * (∏ i ∈ t, Function.update y e b i)) =
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) +
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a +
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * b +
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a * b)
    (hray : ∀ (x y : E → ℝ), (∀ i ∈ U, 0 < x i) → (∀ i ∈ U, 0 < y i) →
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) *
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) ≤
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) *
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)))
    (hcap : ∀ (x y : E → ℝ), (∀ i ∈ insert e U, 0 < x i) → (∀ i ∈ insert e U, 0 < y i) →
      ∏ i ∈ insert e U, (x i) ^ (p i) * (y i) ^ (1 - p i) ≤
        ∑ s ∈ (insert e U).powerset, ∑ t ∈ (insert e U).powerset,
          c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) :
    ∀ (x y : E → ℝ), (∀ i ∈ U, 0 < x i) → (∀ i ∈ U, 0 < y i) →
      ∏ i ∈ U, (x i) ^ (p i) * (y i) ^ (1 - p i) ≤
        ∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
          (c (insert e s) t / p e + c s (insert e t) / (1 - p e)) *
            (∏ i ∈ s, x i) * (∏ i ∈ t, y i) := by
  intro x y hx hy
  let A := ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)
  let B := ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)
  let C := ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)
  let D := ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)
  let Φ := ∏ i ∈ U, (x i) ^ (p i) * (y i) ^ (1 - p i)
  have hmem0 : ∀ s ∈ U.powerset, s ∈ (insert e U).powerset := fun s hs =>
    Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hs).trans (Finset.subset_insert e U))
  have hmem1 : ∀ s ∈ U.powerset, insert e s ∈ (insert e U).powerset := fun s hs =>
    Finset.mem_powerset.mpr (Finset.insert_subset_insert e (Finset.mem_powerset.mp hs))
  have hpx : ∀ s ∈ U.powerset, 0 ≤ ∏ i ∈ s, x i := fun s hs =>
    Finset.prod_nonneg (fun i hi => (hx i (Finset.mem_powerset.mp hs hi)).le)
  have hpy : ∀ t ∈ U.powerset, 0 ≤ ∏ i ∈ t, y i := fun t ht =>
    Finset.prod_nonneg (fun i hi => (hy i (Finset.mem_powerset.mp ht hi)).le)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun s hs => Finset.sum_nonneg (fun t ht =>
    mul_nonneg (mul_nonneg (hc s (hmem0 s hs) t (hmem0 t ht)) (hpx s hs)) (hpy t ht)))
  have hB : 0 ≤ B := Finset.sum_nonneg (fun s hs => Finset.sum_nonneg (fun t ht =>
    mul_nonneg (mul_nonneg (hc _ (hmem1 s hs) t (hmem0 t ht)) (hpx s hs)) (hpy t ht)))
  have hC : 0 ≤ C := Finset.sum_nonneg (fun s hs => Finset.sum_nonneg (fun t ht =>
    mul_nonneg (mul_nonneg (hc s (hmem0 s hs) _ (hmem1 t ht)) (hpx s hs)) (hpy t ht)))
  have hD : 0 ≤ D := Finset.sum_nonneg (fun s hs => Finset.sum_nonneg (fun t ht =>
    mul_nonneg (mul_nonneg (hc _ (hmem1 s hs) _ (hmem1 t ht)) (hpx s hs)) (hpy t ht)))
  have hΦ : 0 ≤ Φ := Finset.prod_nonneg (fun i hi =>
    mul_nonneg (Real.rpow_pos_of_pos (hx i hi) _).le (Real.rpow_pos_of_pos (hy i hi) _).le)
  have hcap_ab : ∀ a b : ℝ, 0 < a → 0 < b → Φ * a ^ (p e) * b ^ (1 - p e) ≤ A + B * a + C * b + D * a * b := by
    intro a b ha hb
    have h1 := hcap (Function.update x e a) (Function.update y e b)
      (fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · simpa using ha
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi' he)]; exact hx i hi')
      (fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · simpa using hb
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi' he)]; exact hy i hi')
    rw [hsplit x y a b] at h1
    rw [Finset.prod_insert he, Function.update_self, Function.update_self] at h1
    have hprod_eq : ∏ i ∈ U, (Function.update x e a i) ^ (p i) * (Function.update y e b i) ^ (1 - p i) = Φ := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hne : i ≠ e := ne_of_mem_of_not_mem hi he
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
    rw [hprod_eq] at h1
    linarith
  have hmain := ind_scalar_join hA hB hC hD hp_e.1 (by linarith [hp_e.2]) (by ring) hΦ (hray x y hx hy) hcap_ab
  have hrhs_eq : ∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
      (c (insert e s) t / p e + c s (insert e t) / (1 - p e)) *
        (∏ i ∈ s, x i) * (∏ i ∈ t, y i) = B / p e + C / (1 - p e) := by
    have hstep : ∀ s ∈ U.powerset, ∀ t ∈ U.powerset,
        (c (insert e s) t / p e + c s (insert e t) / (1 - p e)) *
          (∏ i ∈ s, x i) * (∏ i ∈ t, y i) =
        c (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) / p e +
          c s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) / (1 - p e) := by
      intro s _ t _; ring
    calc ∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
          (c (insert e s) t / p e + c s (insert e t) / (1 - p e)) *
            (∏ i ∈ s, x i) * (∏ i ∈ t, y i)
        = ∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
            (c (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) / p e +
              c s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) / (1 - p e)) :=
          Finset.sum_congr rfl (fun s hs => Finset.sum_congr rfl (fun t ht => hstep s hs t ht))
      _ = (∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
            c (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) / p e) +
          (∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
            c s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) / (1 - p e)) := by
          simp only [Finset.sum_add_distrib]
      _ = B / p e + C / (1 - p e) := by
          simp only [← Finset.sum_div, B, C]
  rw [hrhs_eq]
  exact hmain

/-- Full Finset contraction formula: iteratively contracting all edges in `U` from `c`
yields `1 ≤ ∑ s ∈ U.powerset, c s (U \ s) * (∏ e ∈ s, (p e)⁻¹) * (∏ e ∈ U \ s, (1 - p e)⁻¹)`. -/
private lemma ind_contract_all (U : Finset E)
    (c : Finset E → Finset E → ℝ) (p : E → ℝ)
    (hp : ∀ e ∈ U, 0 < p e ∧ p e < 1)
    (hc : ∀ s ∈ U.powerset, ∀ t ∈ U.powerset, 0 ≤ c s t)
    (hstab : ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ U, 0 < (r * z i).im) →
      (∀ i ∈ U, 0 < (r * w i).im) →
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
        (c s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0)
    (hcap : ∀ (x y : E → ℝ), (∀ i ∈ U, 0 < x i) → (∀ i ∈ U, 0 < y i) →
      ∏ i ∈ U, (x i) ^ (p i) * (y i) ^ (1 - p i) ≤
        ∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
          c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i))
    (htheory_split : ∀ (V : Finset E) (e : E) (_he : e ∉ V)
      (d : Finset E → Finset E → ℝ) (x y : E → ℝ) (a b : ℝ),
      (∑ s ∈ (insert e V).powerset, ∑ t ∈ (insert e V).powerset,
        d s t * (∏ i ∈ s, Function.update x e a i) * (∏ i ∈ t, Function.update y e b i)) =
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) +
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a +
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * b +
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a * b)
    (htheory_rayleigh : ∀ (V : Finset E) (e : E) (_he : e ∉ V)
      (d : Finset E → Finset E → ℝ) (x y : E → ℝ),
      (∀ i ∈ V, 0 < x i) → (∀ i ∈ V, 0 < y i) →
      (∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ insert e V, 0 < (r * z i).im) →
        (∀ i ∈ insert e V, 0 < (r * w i).im) →
        (∑ s ∈ (insert e V).powerset, ∑ t ∈ (insert e V).powerset,
          (d s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) →
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) *
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) ≤
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) *
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)))
    (htheory_contract : ∀ (V : Finset E) (e : E) (_he : e ∉ V)
      (d : Finset E → Finset E → ℝ) (u v : ℝ), 0 < u → 0 < v →
      (∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ insert e V, 0 < (r * z i).im) →
        (∀ i ∈ insert e V, 0 < (r * w i).im) →
        (∑ s ∈ (insert e V).powerset, ∑ t ∈ (insert e V).powerset,
          (d s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) →
      0 < (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, (d (insert e s) t / u + d s (insert e t) / v)) →
      ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ V, 0 < (r * z i).im) →
        (∀ i ∈ V, 0 < (r * w i).im) →
        (∑ s ∈ V.powerset, ∑ t ∈ V.powerset,
          ((d (insert e s) t / u + d s (insert e t) / v : ℝ) : ℂ) *
            (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) :
    1 ≤ ∑ s ∈ U.powerset, c s (U \ s) * (∏ e ∈ s, (p e)⁻¹) * (∏ e ∈ U \ s, (1 - p e)⁻¹) := by
  induction U using Finset.induction_on generalizing c with
  | empty =>
    have h1 := hcap (fun _ => 1) (fun _ => 1) (by simp) (by simp)
    simpa using h1
  | @insert e V he ih =>
    have hpe := hp e (Finset.mem_insert_self e V)
    have hpV : ∀ i ∈ V, 0 < p i ∧ p i < 1 := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    let f : Finset E → Finset E → ℝ := fun s t =>
      c (insert e s) t / p e + c s (insert e t) / (1 - p e)
    have hf_nn : ∀ s ∈ V.powerset, ∀ t ∈ V.powerset, 0 ≤ f s t := by
      intro s hs t ht
      have hs0 : s ∈ (insert e V).powerset := Finset.mem_powerset.mpr
        ((Finset.mem_powerset.mp hs).trans (Finset.subset_insert e V))
      have ht0 : t ∈ (insert e V).powerset := Finset.mem_powerset.mpr
        ((Finset.mem_powerset.mp ht).trans (Finset.subset_insert e V))
      have hs1 : insert e s ∈ (insert e V).powerset := Finset.mem_powerset.mpr
        (Finset.insert_subset_insert e (Finset.mem_powerset.mp hs))
      have ht1 : insert e t ∈ (insert e V).powerset := Finset.mem_powerset.mpr
        (Finset.insert_subset_insert e (Finset.mem_powerset.mp ht))
      exact add_nonneg (div_nonneg (hc _ hs1 _ ht0) hpe.1.le)
        (div_nonneg (hc _ hs0 _ ht1) (by linarith [hpe.2]))
    have hf_cap : ∀ (x y : E → ℝ), (∀ i ∈ V, 0 < x i) → (∀ i ∈ V, 0 < y i) →
        ∏ i ∈ V, (x i) ^ (p i) * (y i) ^ (1 - p i) ≤
          ∑ s ∈ V.powerset, ∑ t ∈ V.powerset, f s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) :=
      ind_contract_cap V e he c p hpe hc (htheory_split V e he c)
        (fun x y hx hy => htheory_rayleigh V e he c x y hx hy hstab) hcap
    have hf_pos : 0 < ∑ s ∈ V.powerset, ∑ t ∈ V.powerset, f s t := by
      have h1 := hf_cap (fun _ => 1) (fun _ => 1) (fun _ _ => one_pos) (fun _ _ => one_pos)
      simp only [Real.one_rpow, mul_one, Finset.prod_const_one] at h1
      linarith
    have hf_stab := htheory_contract V e he c (p e) (1 - p e) hpe.1 (by linarith [hpe.2]) hstab hf_pos
    have hih := ih f hpV hf_nn hf_stab hf_cap
    refine le_trans hih ?_
    -- Show ∑ s ∈ V.powerset, f s (V \ s) * ... = ∑ s ∈ (insert e V).powerset, c s (insert e V \ s) * ...
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hsplit_sum :
            ∑ s ∈ V.powerset, f s (V \ s) * (∏ i ∈ s, (p i)⁻¹) * (∏ i ∈ V \ s, (1 - p i)⁻¹) =
            (∑ s ∈ V.powerset, c s (insert e (V \ s)) * (∏ i ∈ s, (p i)⁻¹) *
              ((1 - p e)⁻¹ * ∏ i ∈ V \ s, (1 - p i)⁻¹)) +
            (∑ s ∈ V.powerset, c (insert e s) (V \ s) * ((p e)⁻¹ * ∏ i ∈ s, (p i)⁻¹) *
              (∏ i ∈ V \ s, (1 - p i)⁻¹)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          dsimp [f]; ring
        rw [hsplit_sum]
        apply le_of_eq
        congr 1
        · refine Finset.sum_congr rfl (fun s hs => ?_)
          have hes : e ∉ s := fun h => he (Finset.mem_powerset.mp hs h)
          have hdiff : insert e V \ s = insert e (V \ s) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxV, hxs⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxV, hxs⟩
            · rintro (rfl | ⟨hxV, hxs⟩)
              · exact ⟨Or.inl rfl, hes⟩
              · exact ⟨Or.inr hxV, hxs⟩
          have heV : e ∉ V \ s := fun h => he (Finset.mem_sdiff.mp h).1
          rw [hdiff, Finset.prod_insert heV]
        · refine Finset.sum_congr rfl (fun s hs => ?_)
          have hes : e ∉ s := fun h => he (Finset.mem_powerset.mp hs h)
          have hdiff : insert e V \ insert e s = V \ s := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxV, hne⟩
              · exact absurd (Or.inl rfl) hne
              · exact ⟨hxV, fun h => hne (Or.inr h)⟩
            · rintro ⟨hxV, hxs⟩
              refine ⟨Or.inr hxV, ?_⟩
              rintro (rfl | h)
              · exact he hxV
              · exact hxs h
          rw [hdiff, Finset.prod_insert hes]
      · intro s1 hs1 s2 hs2 heq
        have h1 : e ∉ s1 := fun h => he (Finset.mem_powerset.mp hs1 h)
        have h2 : e ∉ s2 := fun h => he (Finset.mem_powerset.mp hs2 h)
        ext x
        by_cases hx : x = e
        · subst hx; simp [h1, h2]
        · have := Finset.ext_iff.mp heq x
          simpa [Finset.mem_insert, hx] using this
    · rw [Finset.disjoint_left]
      intro s hs1 hs2
      rcases Finset.mem_image.mp hs2 with ⟨t, _, rfl⟩
      exact he (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self e t))

/-- Main active-set `M = 1` theorem matching Comp R34's exact interface,
taking Theory's 4 lemmas and Comp's expansion lemma as arguments. -/
private lemma ind_active_m1 (U : Finset E) (R S : Multiset (Multiset E)) (p : E → ℝ)
    (hRS : R.sum = S.sum) (hnd : R.sum.Nodup) (hU : R.sum.toFinset = U)
    (hp : ∀ e ∈ U, 0 < p e ∧ p e < 1)
    (hmargin : ∀ t ∈ R + S, ∑ e ∈ t.toFinset, p e = 1)
    (hcomp_expand_R : ∀ (T : Multiset (Multiset E)) (u v : E → ℝ),
      T.sum.Nodup → T.sum.toFinset = U →
      (T.map fun t => ∑ e ∈ t.toFinset, u e * ∏ d ∈ t.toFinset.erase e, v d).prod =
        ∑ s ∈ U.powerset,
          if ∀ t ∈ T, (t.toFinset ∩ s).card = 1 then
            (∏ e ∈ s, u e) * ∏ e ∈ U \ s, v e
          else 0)
    (hcomp_expand_C : ∀ (T : Multiset (Multiset E)) (u v : E → ℂ),
      T.sum.Nodup → T.sum.toFinset = U →
      (T.map fun t => ∑ e ∈ t.toFinset, u e * ∏ d ∈ t.toFinset.erase e, v d).prod =
        ∑ s ∈ U.powerset,
          if ∀ t ∈ T, (t.toFinset ∩ s).card = 1 then
            (∏ e ∈ s, u e) * ∏ e ∈ U \ s, v e
          else 0)
    (htheory_initial : ∀ (x y : E → ℂ) (w : ℂ),
      (∀ i ∈ U, 0 < (w * x i).im) → (∀ i ∈ U, 0 < (w * y i).im) →
      (R.map fun t => ∑ e ∈ t.toFinset, (p e : ℂ) * x e).prod *
        (S.map fun t => ∑ e ∈ t.toFinset, (p e : ℂ) * ∏ d ∈ t.toFinset.erase e, y d).prod ≠ 0)
    (htheory_split : ∀ (V : Finset E) (e : E) (_he : e ∉ V)
      (d : Finset E → Finset E → ℝ) (x y : E → ℝ) (a b : ℝ),
      (∑ s ∈ (insert e V).powerset, ∑ t ∈ (insert e V).powerset,
        d s t * (∏ i ∈ s, Function.update x e a i) * (∏ i ∈ t, Function.update y e b i)) =
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) +
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a +
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * b +
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a * b)
    (htheory_rayleigh : ∀ (V : Finset E) (e : E) (_he : e ∉ V)
      (d : Finset E → Finset E → ℝ) (x y : E → ℝ),
      (∀ i ∈ V, 0 < x i) → (∀ i ∈ V, 0 < y i) →
      (∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ insert e V, 0 < (r * z i).im) →
        (∀ i ∈ insert e V, 0 < (r * w i).im) →
        (∑ s ∈ (insert e V).powerset, ∑ t ∈ (insert e V).powerset,
          (d s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) →
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) *
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) ≤
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) *
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)))
    (htheory_contract : ∀ (V : Finset E) (e : E) (_he : e ∉ V)
      (d : Finset E → Finset E → ℝ) (u v : ℝ), 0 < u → 0 < v →
      (∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ insert e V, 0 < (r * z i).im) →
        (∀ i ∈ insert e V, 0 < (r * w i).im) →
        (∑ s ∈ (insert e V).powerset, ∑ t ∈ (insert e V).powerset,
          (d s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) →
      0 < (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, (d (insert e s) t / u + d s (insert e t) / v)) →
      ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ V, 0 < (r * z i).im) →
        (∀ i ∈ V, 0 < (r * w i).im) →
        (∑ s ∈ V.powerset, ∑ t ∈ V.powerset,
          ((d (insert e s) t / u + d s (insert e t) / v : ℝ) : ℂ) *
            (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) :
    1 ≤ ∑ s ∈ U.powerset,
      if ∀ t ∈ R + S, (t.toFinset ∩ s).card = 1 then
        (∏ e ∈ s, p e) * ∏ e ∈ U \ s, (1 - p e)⁻¹
      else 0 := by
  let c : Finset E → Finset E → ℝ := fun s t =>
    (if ∀ r ∈ R, (r.toFinset ∩ s).card = 1 then ∏ e ∈ s, p e else 0) *
    (if ∀ q ∈ S, (q.toFinset ∩ (U \ t)).card = 1 then ∏ e ∈ U \ t, p e else 0)
  have hndS : S.sum.Nodup := hRS ▸ hnd
  have hUS : S.sum.toFinset = U := by rw [← hRS, hU]
  have hc_nn : ∀ s ∈ U.powerset, ∀ t ∈ U.powerset, 0 ≤ c s t := by
    intro s hs t ht
    refine mul_nonneg ?_ ?_
    · split_ifs
      · exact Finset.prod_nonneg (fun e he => (hp e (Finset.mem_powerset.mp hs he)).1.le)
      · exact le_rfl
    · split_ifs
      · exact Finset.prod_nonneg (fun e he => (hp e (Finset.mem_sdiff.mp he).1).1.le)
      · exact le_rfl
  have hevalR : ∀ (x y : E → ℝ),
      (R.map fun t => ∑ e ∈ t.toFinset, p e * x e).prod *
        (S.map fun t => ∑ e ∈ t.toFinset, p e * ∏ d ∈ t.toFinset.erase e, y d).prod =
      ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) := by
    intro x y
    have h1 : (R.map fun t => ∑ e ∈ t.toFinset, p e * x e).prod =
        ∑ s ∈ U.powerset,
          (if ∀ t ∈ R, (t.toFinset ∩ s).card = 1 then ∏ e ∈ s, p e else 0) * (∏ e ∈ s, x e) := by
      have hex := hcomp_expand_R R (fun e => p e * x e) (fun _ => 1) hnd hU
      simp only [Finset.prod_const_one, mul_one] at hex
      rw [hex]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      split_ifs
      · rw [Finset.prod_mul_distrib]
      · simp
    have h2 : (S.map fun t => ∑ e ∈ t.toFinset, p e * ∏ d ∈ t.toFinset.erase e, y d).prod =
        ∑ t ∈ U.powerset,
          (if ∀ q ∈ S, (q.toFinset ∩ (U \ t)).card = 1 then ∏ e ∈ U \ t, p e else 0) *
            (∏ e ∈ t, y e) := by
      have hex := hcomp_expand_R S p y hndS hUS
      rw [hex]
      refine Finset.sum_nbij (fun r => U \ r) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro r1 hr1 r2 hr2 heq
        dsimp only at heq
        have h1' := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hr1)
        have h2' := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hr2)
        rw [← h1', ← h2', heq]
      · intro t ht
        refine ⟨U \ t, Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht)⟩
      · intro r hr
        rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hr)]
        split_ifs <;> simp
    rw [h1, h2, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
    dsimp [c]; ring
  have hevalC : ∀ (x y : E → ℂ),
      (R.map fun t => ∑ e ∈ t.toFinset, (p e : ℂ) * x e).prod *
        (S.map fun t => ∑ e ∈ t.toFinset, (p e : ℂ) * ∏ d ∈ t.toFinset.erase e, y d).prod =
      ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, (c s t : ℂ) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) := by
    intro x y
    have h1 : (R.map fun t => ∑ e ∈ t.toFinset, (p e : ℂ) * x e).prod =
        ∑ s ∈ U.powerset,
          ((if ∀ t ∈ R, (t.toFinset ∩ s).card = 1 then ∏ e ∈ s, p e else 0 : ℝ) : ℂ) *
            (∏ e ∈ s, x e) := by
      have hex := hcomp_expand_C R (fun e => (p e : ℂ) * x e) (fun _ => 1) hnd hU
      simp only [Finset.prod_const_one, mul_one] at hex
      rw [hex]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      split_ifs
      · rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
      · simp
    have h2 : (S.map fun t => ∑ e ∈ t.toFinset, (p e : ℂ) * ∏ d ∈ t.toFinset.erase e, y d).prod =
        ∑ t ∈ U.powerset,
          ((if ∀ q ∈ S, (q.toFinset ∩ (U \ t)).card = 1 then ∏ e ∈ U \ t, p e else 0 : ℝ) : ℂ) *
            (∏ e ∈ t, y e) := by
      have hex := hcomp_expand_C S (fun e => (p e : ℂ)) y hndS hUS
      rw [hex]
      refine Finset.sum_nbij (fun r => U \ r) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro r1 hr1 r2 hr2 heq
        dsimp only at heq
        have h1' := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hr1)
        have h2' := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hr2)
        rw [← h1', ← h2', heq]
      · intro t ht
        refine ⟨U \ t, Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht)⟩
      · intro r hr
        rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hr)]
        split_ifs
        · rw [Complex.ofReal_prod]
        · simp
    rw [h1, h2, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
    dsimp [c]; push_cast; ring
  have hstab : ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ U, 0 < (r * z i).im) →
      (∀ i ∈ U, 0 < (r * w i).im) →
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
        (c s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0 := by
    intro z w r hz hw
    rw [← hevalC z w]
    exact htheory_initial z w r hz hw
  have hcap : ∀ (x y : E → ℝ), (∀ i ∈ U, 0 < x i) → (∀ i ∈ U, 0 < y i) →
      ∏ i ∈ U, (x i) ^ (p i) * (y i) ^ (1 - p i) ≤
        ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) := by
    intro x y hx hy
    rw [← hevalR x y]
    exact ind_init_cap U R S p hRS hnd hU hp hmargin x y hx hy
  have hmain := ind_contract_all U c p hp hc_nn hstab hcap
    htheory_split htheory_rayleigh htheory_contract
  refine le_trans hmain (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hsU : s ⊆ U := Finset.mem_powerset.mp hs
  have hss : U \ (U \ s) = s := Finset.sdiff_sdiff_eq_self hsU
  have hiff : (∀ t ∈ R + S, (t.toFinset ∩ s).card = 1) ↔
      (∀ r ∈ R, (r.toFinset ∩ s).card = 1) ∧ (∀ q ∈ S, (q.toFinset ∩ s).card = 1) := by
    simp only [Multiset.mem_add]
    exact ⟨fun h => ⟨fun r hr => h r (Or.inl hr), fun q hq => h q (Or.inr hq)⟩,
      fun ⟨h1, h2⟩ t ht => ht.elim (h1 t) (h2 t)⟩
  dsimp [c]
  rw [hss]
  by_cases h1 : ∀ r ∈ R, (r.toFinset ∩ s).card = 1
  · by_cases h2 : ∀ q ∈ S, (q.toFinset ∩ s).card = 1
    · rw [if_pos h1, if_pos h2, if_pos (hiff.mpr ⟨h1, h2⟩)]
      have hinv : (∏ e ∈ s, p e) * (∏ e ∈ s, (p e)⁻¹) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one (fun e he => mul_inv_cancel₀ (hp e (hsU he)).1.ne')
      calc (∏ e ∈ s, p e) * (∏ e ∈ s, p e) * (∏ e ∈ s, (p e)⁻¹) * (∏ e ∈ U \ s, (1 - p e)⁻¹)
          = (∏ e ∈ s, p e) * ((∏ e ∈ s, p e) * (∏ e ∈ s, (p e)⁻¹)) * (∏ e ∈ U \ s, (1 - p e)⁻¹) := by ring
        _ = (∏ e ∈ s, p e) * (∏ e ∈ U \ s, (1 - p e)⁻¹) := by rw [hinv, mul_one]
    · have hnot : ¬ ∀ t ∈ R + S, (t.toFinset ∩ s).card = 1 := fun h => h2 (hiff.mp h).2
      rw [if_pos h1, if_neg h2, if_neg hnot]; ring
  · have hnot : ¬ ∀ t ∈ R + S, (t.toFinset ∩ s).card = 1 := fun h => h1 (hiff.mp h).1
    rw [if_neg h1, if_neg hnot]; ring
end Ind

section MainGlue

private lemma m1_active_bound (E : Type) [DecidableEq E] (U : Finset E)
    (R S : Multiset (Multiset E)) (p : E → ℝ)
    (hRS : R.sum = S.sum) (hnd : R.sum.Nodup) (hU : R.sum.toFinset = U)
    (hp : ∀ e ∈ U, 0 < p e ∧ p e < 1)
    (hmargin : ∀ t ∈ R + S, ∑ e ∈ t.toFinset, p e = 1) :
    1 ≤ ∑ s ∈ U.powerset, if ∀ t ∈ R + S, (t.toFinset ∩ s).card = 1 then
      (∏ e ∈ s, p e) * ∏ e ∈ U \ s, (1 - p e)⁻¹ else 0 := by
  have hUS : S.sum.toFinset = U := by rw [← hRS, hU]
  have hR : ∀ t ∈ R, t.toFinset ⊆ U ∧ t.toFinset.Nonempty := by
    intro t ht
    refine ⟨hU ▸ comp_part R ht, Finset.nonempty_iff_ne_empty.mpr fun hempty => ?_⟩
    have hm := hmargin t (Multiset.mem_add.mpr (Or.inl ht))
    rw [hempty, Finset.sum_empty] at hm
    norm_num at hm
  have hS : ∀ t ∈ S, t.toFinset ⊆ U ∧ t.toFinset.Nonempty := by
    intro t ht
    refine ⟨hUS ▸ comp_part S ht, Finset.nonempty_iff_ne_empty.mpr fun hempty => ?_⟩
    have hm := hmargin t (Multiset.mem_add.mpr (Or.inr ht))
    rw [hempty, Finset.sum_empty] at hm
    norm_num at hm
  exact ind_active_m1 U R S p hRS hnd hU hp hmargin
    (fun T u v hn hUT => by rw [← hUT]; exact comp_expand T hn u v)
    (fun T u v hn hUT => by rw [← hUT]; exact comp_expand T hn u v)
    (fun x y w hx hy => theory_initial R S p U (fun i hi => (hp i hi).1) hR hS x y w hx hy)
    (fun V e he d x y a b => theory_split V e he d x y a b)
    (fun V e he d x y hx hy hst => theory_rayleigh V e he d x y hx hy hst)
    (fun V e he d u v hu hv hst hpos => theory_contract V e he d u v hu hv hst hpos)

end MainGlue

theorem main : H1 → H2 → OMA.R_mo_198423_R1.H2 := by
  intro h1 h2 M N hM hMN h2MN E Ω _ R S b f margin legal hRS hnd hsimple hcap hsub hf hcover
  by_cases hM1 : M = 1
  · subst hM1
    exact comp_m1_from_active m1_active_bound N (by omega) E Ω R S b f hRS hnd hcap hf hcover
  · by_cases hM2 : M = 2
    · subst hM2
      exact h1 N (by omega) E Ω R S b f hRS hnd hsimple hcap hsub hf hcover
    · exact h2 M N (by omega) h2MN E Ω R S b f hRS hnd hsimple hcap hsub hf hcover

end OMA.R_mo_198423_R1_H2_R1

/-! The finite orthogonal expansion in the balanced case of Kashyap's
binomial matrix inequality (MathOverflow 198423). -/

namespace Kashyap

open Finset

section Expansion
variable {E : Type*} [Fintype E] [DecidableEq E] {X D : E → Type*}
variable [∀ e, Fintype (X e)] [∀ e, Fintype (D e)]

/-- The coefficient of a product of edge polynomials in a joint law. -/
def moment (law : (∀ e, X e) → ℚ) (p : ∀ e, D e → X e → ℚ) (d : ∀ e, D e) : ℚ :=
  ∑ x, law x * ∏ e, p e (d e) (x e)

private theorem expand_product {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (g : ∀ i, κ i → ℚ) : ∏ i, ∑ j, g i j = ∑ x : ∀ i, κ i, ∏ i, g i (x i) := by
  classical
  simpa using prod_univ_sum (fun i => (univ : Finset (κ i))) g

/-- Expand independent kernels on every edge, then interchange the finite sums. -/
theorem expand_kernels (row col : (∀ e, X e) → ℚ) (p : ∀ e, D e → X e → ℚ)
    (c : ∀ e, D e → ℚ) (K : ∀ e, X e → X e → ℚ)
    (expansion : ∀ e x y, K e x y = ∑ l, c e l * (p e l x * p e l y)) :
    (∑ x, ∑ y, row x * col y * ∏ e, K e (x e) (y e)) =
      ∑ d, (∏ e, c e (d e)) * moment row p d * moment col p d := by
  classical
  simp_rw [expansion,expand_product,prod_mul_distrib,mul_sum]
  conv_lhs => arg 2; intro x; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  unfold moment
  conv_rhs => rw [mul_assoc,Fintype.sum_mul_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  ring

/-- Reproduction of the diagonal from a finite rational orthogonal basis. -/
theorem diagonal_of_basis {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
    (basis : Module.Basis J ℚ (ι → ℚ)) (w : ι → ℚ) (hw : ∀ i, w i ≠ 0)
    (norm : J → ℚ) (hn : ∀ j, norm j ≠ 0)
    (orth : ∀ i j, (∑ x, w x * basis i x * basis j x) = if i=j then norm i else 0)
    (x y : ι) :
    (if x=y then (w x)⁻¹ else 0) = ∑ j, (norm j)⁻¹ * (basis j x * basis j y) := by
  classical
  let f (z : ι) : ℚ := if z=x then (w x)⁻¹ else 0
  let a := basis.repr f
  have repr (z : ι) : ∑ j, a j * basis j z = f z := by
    simpa [a] using congrFun (basis.sum_repr f) z
  have coeff (j : J) : a j * norm j = basis j x := by
    calc
      _ = ∑ i, a i * (if i=j then norm i else 0) := by simp
      _ = ∑ i, ∑ z, a i * (w z*basis i z*basis j z) := by simp_rw [←orth,mul_sum]
      _ = ∑ z, w z * (∑ i, a i*basis i z) * basis j z := by
        rw [sum_comm]
        apply sum_congr rfl
        intro z _
        rw [mul_sum,sum_mul]
        apply sum_congr rfl
        intro i _
        ring
      _ = ∑ z, w z * f z * basis j z := by simp_rw [repr]
      _ = basis j x := by simp [f,mul_ite,ite_mul,hw]
  calc
    _ = f y := by simp [f,eq_comm]
    _ = ∑ j, a j*basis j y := (repr y).symm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [←coeff j]
      field_simp [hn j]

theorem collision_ge_one [∀ e, DecidableEq (X e)]
    (row col : (∀ e, X e) → ℚ) (h : ∀ e, X e → ℚ) (p : ∀ e, D e → X e → ℚ)
    (c : ∀ e, D e → ℚ) (cpos : ∀ e l, 0 ≤ c e l) (d0 : ∀ e, D e)
    (normRow : ∑ x, row x = 1) (normCol : ∑ x, col x = 1)
    (c0 : ∀ e, c e (d0 e) = 1) (p0 : ∀ e x, p e (d0 e) x = 1)
    (diag : ∀ e x y, (if x=y then (h e x)⁻¹ else 0) = ∑ l, c e l*(p e l x*p e l y))
    (sign : ∀ d, 0 ≤ moment row p d * moment col p d) :
    1 ≤ ∑ x, row x * col x * ∏ e, (h e (x e))⁻¹ := by
  classical
  let K := fun (e:E) (x y:X e) => if x=y then (h e x)⁻¹ else (0:ℚ)
  have kprod (x y : ∀ e, X e) : (∏ e, K e (x e) (y e)) =
      if x=y then ∏ e, (h e (x e))⁻¹ else 0 := by
    split_ifs with eq
    · subst y; simp [K]
    · obtain ⟨e,he⟩ : ∃ e, x e ≠ y e := by simpa [funext_iff] using eq
      exact prod_eq_zero (mem_univ e) (by simp [K,he])
  have combined := expand_kernels row col p c K diag
  simp_rw [kprod,mul_ite,mul_zero] at combined
  simp at combined
  simp only [prod_inv_distrib] at *
  rw [combined]
  have term (d : ∀ e, D e) : 0 ≤ (∏ e, c e (d e))*moment row p d*moment col p d := by
    rw [mul_assoc]
    exact mul_nonneg (prod_nonneg fun _ _ => cpos ..) (sign d)
  have lower := single_le_sum (f:=fun d => (∏ e, c e (d e))*moment row p d*moment col p d)
    (fun d _ => term d) (mem_univ d0)
  simpa [moment,c0,p0,normRow,normCol] using lower

end Expansion
end Kashyap

/-! Exact generating functions for the local sampling recurrence in Kashyap's
balanced-margin inequality. Binomial counts are encoded as coefficients,
so taking a fixed-size sample is a coefficient extraction. -/

namespace Kashyap.Sampling
open Finset Polynomial

/-- Count assignments of b binary slots, weighting those with x ones by f(x). -/
noncomputable def W (b : ℕ) (f : ℕ → ℚ) : ℚ[X] :=
  ∑ x ∈ range (b+1), monomial x ((b.choose x:ℚ)*f x)

@[simp] theorem coeff_W (b : ℕ) (f : ℕ → ℚ) (x : ℕ) :
    (W b f).coeff x = (b.choose x:ℚ)*f x := by
  classical
  rw [W,finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases h : x ≤ b
  · simp [show x < b+1 by omega]
  · simp [Nat.choose_eq_zero_of_lt (show b < x by omega),show ¬x < b+1 by omega]

theorem W_sub (b : ℕ) (f g : ℕ → ℚ) :
    W b (fun x => f x - g x) = W b f - W b g := by
  ext x
  simp [mul_sub]

theorem W_succ (b : ℕ) (f : ℕ → ℚ) :
    W (b+1) f = W b f + X * W b (fun x => f (x+1)) := by
  ext x
  cases x with
  | zero => simp
  | succ x => simp [Nat.choose_succ_succ,add_mul,add_comm]

theorem W_derivative (b : ℕ) (f : ℕ → ℚ) :
    (W (b+1) f).derivative = C ((b:ℚ)+1)*W b (fun x => f (x+1)) := by
  ext x
  simp only [coeff_derivative,coeff_W,coeff_C_mul]
  have h : ((b:ℚ)+1)*(b.choose x:ℚ) = ((b+1).choose (x+1):ℚ)*((x:ℚ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq b x
  nlinarith only [congrArg (fun y : ℚ => y*f (x+1)) h]

/-- The operator induced by removing one marked slot from an exterior block. -/
theorem exterior_difference (b : ℕ) (f : ℕ → ℚ) :
    C ((b:ℚ)+1)*W (b+1) f - (1+X)*(W (b+1) f).derivative =
      -C ((b:ℚ)+1)*W b (fun x => f (x+1)-f x) := by
  rw [W_derivative,W_succ,W_sub]
  ring

private theorem coeff_euler (U : ℚ[X]) (x : ℕ) : (X*U.derivative).coeff x = x*U.coeff x := by
  cases x <;> simp [coeff_derivative,mul_comm]

/-- The polynomial adjoint of the forward difference on a balanced slice. -/
def raise (m a : ℕ) (f : ℕ → ℚ) (x : ℕ) : ℚ :=
  x*((m:ℚ)-a+x)*f (x-1) - ((a:ℚ)-x)*((m:ℚ)-x)*f x

private theorem choose_gap (b x : ℕ) :
    ((b+1).choose x:ℚ)*((b:ℚ)+1-x) = ((b:ℚ)+1)*(b.choose x:ℚ) := by
  by_cases hx : x ≤ b+1
  · have h := Nat.choose_mul_succ_eq b x
    have h' : (b.choose x:ℚ)*((b+1:ℕ):ℚ) = ((b+1).choose x:ℚ)*((b+1-x:ℕ):ℚ) := by exact_mod_cast h
    rw [Nat.cast_sub hx,Nat.cast_add_one] at h'
    linarith only [h']
  · rw [Nat.choose_eq_zero_of_lt (show b+1<x by omega),Nat.choose_eq_zero_of_lt (show b<x by omega)]
    simp

theorem W_raise (m a : ℕ) (f : ℕ → ℚ) :
    W (a+1) (raise m (a+1) f) = C ((a:ℚ)+1)*
      ((C ((m:ℚ)-a)*X - C (m:ℚ))*W a f + (1+X)*(X*(W a f).derivative)) := by
  let U := W a f
  have eq : (C ((m:ℚ)-a)*X-C (m:ℚ))*U + (1+X)*(X*U.derivative) =
      C ((m:ℚ)-a)*(X*U)-C (m:ℚ)*U + (X*U.derivative + X*(X*U.derivative)) := by ring
  change _ = C ((a:ℚ)+1)*((C ((m:ℚ)-a)*X-C (m:ℚ))*U+(1+X)*(X*U.derivative))
  rw [eq]
  ext x
  simp only [coeff_W,coeff_C_mul,coeff_add,coeff_sub,coeff_euler]
  cases x with
  | zero => simp [U,raise]; ring
  | succ x =>
    have h : ((a:ℚ)+1)*(a.choose x:ℚ) = ((a+1).choose (x+1):ℚ)*((x:ℚ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq a x
    have g := choose_gap a (x+1)
    simp only [U,coeff_X_mul,coeff_euler,coeff_W,raise,Nat.add_sub_cancel,Nat.cast_succ] at *
    linear_combination (norm := ring_nf) (-(m:ℚ)+a-x)*f x*h + (-(m:ℚ)+x+1)*f (x+1)*g

/-- Integration by parts on a fixed coefficient of a product. -/
theorem coefficient_transfer (m a : ℕ) (U V : ℚ[X]) :
    (((C ((m:ℚ)+1-a)*X - C ((m:ℚ)+1))*U + (1+X)*(X*U.derivative))*V).coeff (m+1) =
    (U*(C (2*((m:ℚ)+1)-((a:ℚ)+1))*V - (1+X)*V.derivative)).coeff m := by
  have identity : ((C ((m:ℚ)+1-a)*X-C ((m:ℚ)+1))*U+(1+X)*(X*U.derivative))*V =
      C ((m:ℚ)+1-a)*(X*(U*V)) - C ((m:ℚ)+1)*(U*V) +
      (X*(U*V).derivative + X*(X*(U*V).derivative)) - X*(U*((1+X)*V.derivative)) := by
    rw [derivative_mul]; ring
  rw [identity,show U*(C (2*((m:ℚ)+1)-((a:ℚ)+1))*V-(1+X)*V.derivative)=
      C (2*((m:ℚ)+1)-((a:ℚ)+1))*(U*V)-U*((1+X)*V.derivative) by ring]
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_euler,coeff_derivative]
  ring

private theorem exterior_all (b : ℕ) (f : ℕ → ℚ) :
    C (b:ℚ)*W b f - (1+X)*(W b f).derivative = -C (b:ℚ)*W (b-1) (fun x => f (x+1)-f x) := by
  cases b with
  | zero => simp [W]
  | succ b => simpa using exterior_difference b f

/-- Select the block in which the partner of a removed slot lies. -/
theorem exterior_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℕ) (f : ι → ℕ → ℚ) :
    C (∑ i, (b i:ℚ))*(∏ i, W (b i) (f i)) - (1+X)*(∏ i, W (b i) (f i)).derivative =
      ∑ i, -C (b i:ℚ)*W (b i-1) (fun x => f i (x+1)-f i x)*∏ j ∈ univ.erase i, W (b j) (f j) := by
  classical
  rw [map_sum,sum_mul,derivative_prod_finset,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  let T := ∏ j ∈ univ.erase i, W (b j) (f j)
  have fac : (∏ j, W (b j) (f j)) = W (b i) (f i)*T := (mul_prod_erase _ _ (mem_univ i)).symm
  rw [fac,←exterior_all]
  dsimp only [T]
  ring

/-- Mixed-moment recursion for the unnormalized balanced hypergeometric law.
Each summand removes one slot from the distinguished block and its chosen
partner block, and transfers a forward difference to the partner's value. -/
theorem balanced_recurrence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m a : ℕ) (b : ι → ℕ) (Q : ℕ → ℚ) (f : ι → ℕ → ℚ)
    (capacity : a+1+∑ i, b i=2*(m+1)) :
    (W (a+1) (raise (m+1) (a+1) Q) * ∏ i, W (b i) (f i)).coeff (m+1) =
      -((a:ℚ)+1)*∑ i, (b i:ℚ)*(W a Q * W (b i-1) (fun x => f i (x+1)-f i x)*
        ∏ j ∈ univ.erase i, W (b j) (f j)).coeff m := by
  have cap : ((a:ℚ)+1)+∑ i, (b i:ℚ) = 2*((m:ℚ)+1) := by exact_mod_cast capacity
  rw [W_raise,mul_assoc,coeff_C_mul,Nat.cast_add_one,coefficient_transfer,
    show 2*((m:ℚ)+1)-((a:ℚ)+1)=∑ i, (b i:ℚ) by linarith only [cap],exterior_product,mul_sum,finsetSum_coeff]
  rw [neg_mul,←mul_neg,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show W a Q * (-C (b i:ℚ)*W (b i-1) (fun x => f i (x+1)-f i x)*
      ∏ j ∈ univ.erase i, W (b j) (f j)) = - (C (b i:ℚ)*(W a Q*W (b i-1) (fun x => f i (x+1)-f i x)*
      ∏ j ∈ univ.erase i, W (b j) (f j))) by ring]
  simp

end Kashyap.Sampling

/-! Unnormalized symmetric Hahn polynomials for the hypergeometric law on a
balanced sample of m of 2m slots. Parameters are rational so the polynomial
identities also hold at the ends of the discrete supports. -/
namespace Kashyap.Hahn

def raise (m b : ℚ) (f : ℚ → ℚ) (x : ℚ) : ℚ :=
  x*(m-b+x)*f (x-1) - (b-x)*(m-x)*f x

def H : ℕ → ℚ → ℚ → ℚ → ℚ
  | 0, _, _, _ => 1
  | l+1, m, b, x => raise m b (H l (m-1) (b-1)) x

private theorem commutator (m b : ℚ) (f : ℚ → ℚ) (x : ℚ) :
    raise m b f (x+1) - raise m b f x =
    raise (m-1) (b-1) (fun y => f (y+1)-f y) x + 2*m*f x := by
  simp only [raise,add_sub_cancel_right,sub_add_cancel]
  ring

/-- Taking a forward difference lowers degree and removes one slot from
both the block and its complement. -/
theorem difference (l : ℕ) (m b x : ℚ) :
    H (l+1) m b (x+1)-H (l+1) m b x = ((l:ℚ)+1)*(2*m-l)*H l (m-1) (b-1) x := by
  induction l generalizing m b x with
  | zero => simp [H,raise]; ring
  | succ l ih =>
    change raise m b (H (l+1) (m-1) (b-1)) (x+1)-raise m b _ x = _
    rw [commutator]
    simp_rw [ih]
    simp only [H,raise,Nat.cast_succ]
    ring

/-- Looking at the complementary block multiplies degree l by (-1)^l. -/
theorem complement (l : ℕ) (m b x : ℚ) :
    H l m (2*m-b) (m-x) = (-1:ℚ)^l * H l m b x := by
  induction l generalizing m b x with
  | zero => simp [H]
  | succ l ih =>
    simp only [H,raise]
    rw [show 2*m-b-1=2*(m-1)-(b-1) by ring,show m-x-1=(m-1)-x by ring,
      ih (m-1) (b-1) x,show m-x=(m-1)-(x-1) by ring,ih (m-1) (b-1) (x-1),pow_succ]
    ring

/-- Falling factorial in a rational parameter, for the endpoint value. -/
def fall : ℕ → ℚ → ℚ
  | 0, _ => 1
  | l+1, x => x*fall l (x-1)

theorem at_zero (l : ℕ) (m b : ℚ) : H l m b 0 = (-1:ℚ)^l*fall l b*fall l m := by
  induction l generalizing m b with
  | zero => simp [H,fall]
  | succ l ih => simp [H,raise,fall,ih,pow_succ]; ring

private theorem fall_last (l : ℕ) (x : ℚ) : fall (l+1) x = fall l x*(x-l) := by
  induction l generalizing x with
  | zero => simp [fall]
  | succ l ih =>
    change x*fall (l+1) (x-1) = (x*fall l (x-1))*(x-(l+1:ℕ))
    rw [ih]; push_cast; ring

/-- The coefficient of degree l when two slots are removed outside the block. -/
def top (l m : ℚ) := (2*m-l+1)*(2*m-l) / ((2*m-2*l+1)*(2*m-2*l))

/-- The magnitude of the coefficient of degree l-2 in the same change. -/
def lower (l m b : ℚ) := (b-l+2)*(b-l+1)*(m-l+1)*l*(l-1)/(2*(2*m-2*l+1))

private theorem zero_connection (r : ℕ) (m b : ℚ) (hm : (r:ℚ)+2 < m) :
    H (r+2) m b 0 = top (r+2) m*H (r+2) (m-1) b 0-
      lower (r+2) m b*H r (m-1) b 0 := by
  simp only [at_zero]
  have fb := fall_last (r+1) b
  have fm := fall_last (r+1) (m-1)
  have fm' : fall (r+2) m = m*fall (r+1) (m-1) := rfl
  rw [fb,fm',fm,fall_last r b,fall_last r (m-1)]
  simp only [top,lower,Nat.cast_succ,pow_add,pow_two,neg_one_mul]
  field_simp (disch := first | positivity | linarith only [hm])
  ring

def rate (l m : ℚ) := l*(2*m-l+1)

theorem difference_all (l : ℕ) (m b x : ℚ) :
    H l m b (x+1)-H l m b x = rate l m*H (l-1) (m-1) (b-1) x := by
  cases l with
  | zero => simp [H,rate]
  | succ l =>
    rw [difference]
    simp only [Nat.add_sub_cancel,rate,Nat.cast_succ]
    ring

private theorem top_rate (l m : ℚ) (_hm : l < m) :
    top l m*rate l (m-1) = rate l m * top (l-1) (m-1) := by
  unfold top rate
  rw [show 2*(m-1)-2*(l-1) = 2*m-2*l by ring]
  field_simp [show 2*m-2*l+1 ≠ 0 by linarith only [_hm],show 2*m-2*l ≠ 0 by linarith only [_hm]]
  ring

private theorem lower_rate (l m b : ℚ) (_hm : l < m) :
    lower l m b*rate (l-2) (m-1) = rate l m*lower (l-1) (m-1) (b-1) := by
  unfold lower rate
  rw [show 2*(m-1)-2*(l-1) = 2*m-2*l by ring]
  field_simp [show 2*m-2*l+1 ≠ 0 by linarith only [_hm]]
  ring

/-- On an exterior deletion the two degrees have opposite coefficients. -/
theorem connection (l : ℕ) (m b : ℚ) (hm : (l:ℚ) < m) (x : ℕ) :
    H l m b x = top l m*H l (m-1) b x - lower l m b*H (l-2) (m-1) b x := by
  induction l using Nat.strong_induction_on generalizing m b x with
  | h l ih =>
    rcases l with _|l
    · simp [H,top,lower,show 2*m+1 ≠ 0 by linarith,show m ≠ 0 by exact ne_of_gt hm]
    rcases l with _|r
    · norm_num at hm
      change H 1 m b x = top 1 m*H 1 (m-1) b x-lower 1 m b*H 0 (m-1) b x
      norm_num [H,raise,top,lower]
      field_simp (disch := first | positivity | linarith only [hm]); ring
    · change H (r+2) m b x = top ((r+2:ℕ):ℚ) m * H (r+2) (m-1) b x - lower ((r+2:ℕ):ℚ) m b * H (r+2-2) (m-1) b x
      rw [Nat.add_sub_cancel]
      push_cast
      have hr : (r:ℚ)+2 < m := by push_cast at hm; linarith only [hm]
      induction x with
      | zero => simpa using zero_connection r m b hr
      | succ x prev =>
        let L : ℚ := (r:ℚ)+2
        have back := ih (r+1) (by omega) (m-1) (b-1) (by push_cast; linarith only [hr]) x
        have d0 := difference_all (r+2) m b x
        have d1 := difference_all (r+2) (m-1) b x
        have d2 := difference_all r (m-1) b x
        have ir : r+1-2=r-1 := by omega
        simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,show r+2-1=r+1 by omega,ir] at d0 d1 back
        rw [Nat.cast_succ]
        change H (r+2) m b ((x:ℚ)+1) = top L m*H (r+2) (m-1) b ((x:ℚ)+1)-lower L m b*H r (m-1) b ((x:ℚ)+1)
        have htop := top_rate L m hr
        have hlower := lower_rate L m b hr
        rw [show L-1=(r:ℚ)+1 by dsimp [L]; ring] at htop hlower
        rw [show L-2=(r:ℚ) by dsimp [L]; ring] at hlower
        have rr : rate L m * H (r+1) (m-1) (b-1) x =
            (top L m*rate L (m-1))*H (r+1) (m-1-1) (b-1) x -
            (lower L m b*rate r (m-1))*H (r-1) (m-1-1) (b-1) x := by
          rw [back,htop,hlower]
          ring
        dsimp only [L] at rr ⊢
        linear_combination (norm := ring_nf) prev + d0 - (top ((r:ℚ)+2) m)*d1 + (lower ((r:ℚ)+2) m b)*d2 + rr

theorem top_pos {l m : ℚ} (hl : 0 ≤ l) (hm : l < m) : 0 < top l m := by
  unfold top
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

theorem lower_nonneg {l : ℕ} {m b : ℚ} (hl : (l:ℚ) ≤ b) (hm : (l:ℚ) < m) :
    0 ≤ lower l m b := by
  cases l with
  | zero => simp [lower]
  | succ l =>
    unfold lower
    push_cast at *
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)) (by positivity)) (by linarith [Nat.cast_nonneg (α:=ℚ) l])) (by linarith)

end Kashyap.Hahn

/-! Fixed-size sampling as a sum over the possible block counts. -/

namespace Kashyap.Counts

open Finset Polynomial Sampling

/-- Positions in the support of the count in a block of size `b`. -/
abbrev Index (m b : ℕ) := Fin (min b (2*m-b)+1)

/-- Number of selected slots represented by a support position. -/
def count (m b : ℕ) (x : Index m b) : ℕ := b-m+x.val

private theorem coeff_prod_W_fin {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (b : V → ℕ) (f : V → ℕ → ℚ) :
    (∏ i, W (b i) (f i)).coeff m =
      ∑ x : ∀ i, Fin (b i+1), if (∑ i, (x i).val) = m then
        ∏ i, (((b i).choose (x i).val : ℚ) * f i (x i).val) else 0 := by
  have single (i : V) : W (b i) (f i) =
      ∑ x : Fin (b i+1), monomial x.val (((b i).choose x.val : ℚ) * f i x.val) := by
    rw [W]
    exact (Fin.sum_univ_eq_sum_range
      (fun x => monomial x (((b i).choose x : ℚ) * f i x)) (b i+1)).symm
  simp_rw [single, Fintype.prod_sum, finsetSum_coeff]
  apply sum_congr rfl
  intro x _
  simp_rw [← C_mul_X_pow_eq_monomial]
  rw [prod_mul_distrib, ← map_prod C, prod_pow_eq_pow_sum,
    C_mul_X_pow_eq_monomial, coeff_monomial]

/-- The coefficient of the product counts exactly those block allocations with total `m`. -/
theorem coeff_prod_W {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (b : V → ℕ) (f : V → ℕ → ℚ) (cap : ∑ i, b i = 2*m) :
    (∏ i, W (b i) (f i)).coeff m =
      ∑ x : ∀ i, Index m (b i), if (∑ i, count m (b i) (x i)) = m then
        ∏ i, (((b i).choose (count m (b i) (x i)) : ℚ) * f i (count m (b i) (x i)))
      else 0 := by
  rw [coeff_prod_W_fin, ← sum_filter, ← sum_filter]
  have cap_le (i : V) : b i ≤ 2*m := by
    rw [← cap]
    exact single_le_sum (fun j _ => Nat.zero_le (b j)) (mem_univ i)
  have support (x : ∀ i, Fin (b i+1)) (hx : (∑ i, (x i).val) = m) (i : V) :
      b i-m ≤ (x i).val ∧ (x i).val ≤ m := by
    have hb := sum_erase_add univ b (mem_univ i)
    have hx' := sum_erase_add univ (fun j => (x j).val) (mem_univ i)
    have le : (∑ j ∈ univ.erase i, (x j).val) ≤ ∑ j ∈ univ.erase i, b j :=
      sum_le_sum (fun j _ => Nat.le_of_lt_succ (x j).isLt)
    omega
  have emb (x : ∀ i, Index m (b i)) (i : V) : count m (b i) (x i) < b i+1 := by
    have h := (x i).isLt
    have hb := cap_le i
    unfold count
    omega
  have inv (x : ∀ i, Fin (b i+1)) (hx : (∑ i, (x i).val) = m) (i : V) :
      (x i).val - (b i-m) < min (b i) (2*m-b i)+1 := by
    have h := (x i).isLt
    have hb := cap_le i
    have hs := support x hx i
    omega
  symm
  refine sum_bij' (fun x _ i => ⟨count m (b i) (x i), emb x i⟩)
    (fun x hx i => ⟨(x i).val - (b i-m), inv x (mem_filter.mp hx).2 i⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simpa only [mem_filter, mem_univ, true_and] using hx
  · intro x hx
    simp only [mem_filter, mem_univ, true_and]
    convert (mem_filter.mp hx).2 using 2 with i
    have h := (support x (mem_filter.mp hx).2 i).1
    exact Nat.add_sub_of_le h
  · intro x hx
    funext i
    apply Fin.ext
    simp [count]
  · intro x hx
    funext i
    apply Fin.ext
    have h := (support x (mem_filter.mp hx).2 i).1
    unfold count
    simp only
    omega
  · intro x hx
    rfl

theorem W_one (b : ℕ) : W b (fun _ => 1) = (1 + X)^b := by
  ext x
  simp [coeff_one_add_X_pow]

/-- The total number of size-`m` samples is the central binomial coefficient. -/
theorem coeff_prod_W_one {V : Type*} [Fintype V] (m : ℕ) (b : V → ℕ)
    (cap : ∑ i, b i = 2*m) :
    (∏ i, W (b i) (fun _ => 1)).coeff m = ((2*m).choose m : ℚ) := by
  simp_rw [W_one, prod_pow_eq_pow_sum, cap, coeff_one_add_X_pow]

end Kashyap.Counts

/-! Orthogonality and diagonal reproduction for the symmetric Hahn polynomials. -/
namespace Kashyap.Orthogonal

open Polynomial Finset Hahn Sampling

private noncomputable def pair (m b c i j : ℕ) : ℚ :=
  (W b (fun x => H i m b x) * W c (fun x => H j m c x)).coeff m

private theorem W_scale (b : ℕ) (s : ℚ) (f : ℕ → ℚ) :
    W b (fun x => s * f x) = C s * W b f := by
  ext x
  simp [coeff_W]
  ring

private theorem raise_nat (m b i x : ℕ) :
    H (i+1) (m+1:ℕ) (b+1:ℕ) x =
      Sampling.raise (m+1) (b+1) (fun y => H i m b y) x := by
  cases x <;> simp [H,Hahn.raise,Sampling.raise]

private theorem pair_step (m b c i j : ℕ) (cap : b+1+(c+1)=2*(m+1)) :
    pair (m+1) (b+1) (c+1) (i+1) j =
      -((b:ℚ)+1)*((c:ℚ)+1)*rate j ((m:ℚ)+1)*pair m b c i (j-1) := by
  have h := balanced_recurrence (ι:=Unit) m b (fun _ => c+1) (fun x => H i m b x)
    (fun _ x => H j (m+1:ℕ) (c+1:ℕ) x) (by simpa using cap)
  have d (x : ℕ) : H j (m+1:ℕ) (c+1:ℕ) (x+1:ℕ) - H j (m+1:ℕ) (c+1:ℕ) x =
      rate j ((m:ℚ)+1)*H (j-1) m c x := by simpa using difference_all j (m+1:ℕ) (c+1:ℕ) x
  simp only [Finset.univ_unique,Finset.prod_singleton,Finset.sum_singleton,
    Finset.erase_singleton,Finset.prod_empty,mul_one,Nat.add_sub_cancel] at h
  simp_rw [d] at h
  rw [W_scale,show W b (fun x => H i m b x)*(C (rate j ((m:ℚ)+1))*W c (fun x => H (j-1) m c x)) =
      C (rate j ((m:ℚ)+1))*(W b (fun x => H i m b x)*W c (fun x => H (j-1) m c x)) by ring,
    coeff_C_mul] at h
  simp only [pair,raise_nat]
  simp only [Nat.cast_add_one] at h ⊢
  linear_combination h

private theorem pair_lt (m b c i j : ℕ) (cap : b+c=2*m) (hi : i ≤ min b c) (hlt : j < i) :
    pair m b c i j = 0 := by
  induction i generalizing m b c j with
  | zero => omega
  | succ i ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c≠0 by omega)
    rw [pair_step m b c i j cap]
    cases j with
    | zero => simp [rate]
    | succ j => simp [ih m b c j (by omega) (by omega) (by omega)]

private theorem pair_zero_zero (m b c : ℕ) (cap : b+c=2*m) :
    pair m b c 0 0 = ((2*m).choose m : ℚ) := by
  rw [pair,coeff_mul,←cap,Nat.add_choose_eq]
  push_cast
  simp [H]

private theorem pair_sign (m b c i : ℕ) (cap : b+c=2*m) (hi : i ≤ min b c) :
    0 < (-1:ℚ)^i * pair m b c i i := by
  induction i generalizing m b c with
  | zero => simp [pair_zero_zero m b c cap, Nat.choose_pos (show m ≤ 2*m by omega)]
  | succ i ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c≠0 by omega)
    rw [pair_step m b c i (i+1) cap,pow_succ,Nat.add_sub_cancel]
    have pos := ih m b c (by omega) (by omega)
    have im : (i:ℚ) ≤ m := by exact_mod_cast (show i ≤ m by omega)
    have pos' : 0 < rate (i+1:ℕ) ((m:ℚ)+1) := by
      unfold rate
      push_cast
      exact mul_pos (by positivity) (by linarith)
    calc
      0 < (((b:ℚ)+1)*((c:ℚ)+1)*rate (i+1:ℕ) ((m:ℚ)+1))*((-1)^i*pair m b c i i) := by positivity
      _ = _ := by ring

/-- Degree labels and support positions have the same finite cardinality. -/
abbrev Index (m b : ℕ) := Fin (min b (2*m-b)+1)

/-- Number of selected slots represented by a support index. -/
def count (m b : ℕ) (x : Index m b) : ℕ := b-m+x.val

theorem count_bounds (m b : ℕ) (hb : b ≤ 2*m) (x : Index m b) :
    count m b x ≤ b ∧ count m b x ≤ m ∧ m-count m b x ≤ 2*m-b := by
  have := x.isLt
  unfold count
  omega

/-- Hypergeometric probability of a count. -/
def weight (m b : ℕ) (x : Index m b) : ℚ :=
  (b.choose (count m b x):ℚ)*((2*m-b).choose (m-count m b x):ℚ)/((2*m).choose m:ℚ)

def poly (m b : ℕ) (i x : Index m b) : ℚ := H i.val m b (count m b x)

def norm (m b : ℕ) (i : Index m b) : ℚ := ∑ x, weight m b x * poly m b i x * poly m b i x

theorem weight_pos (m b : ℕ) (hb : b ≤ 2*m) (x : Index m b) : 0 < weight m b x := by
  obtain ⟨h₁,_,h₂⟩ := count_bounds m b hb x
  unfold weight
  exact div_pos (mul_pos (by exact_mod_cast Nat.choose_pos h₁) (by exact_mod_cast Nat.choose_pos h₂))
    (by exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega))

/-- Every feasible count occurs at exactly one support position. -/
theorem exists_count (m b z : ℕ) (hb : b ≤ 2*m) (h₁ : z ≤ b) (h₂ : z ≤ m)
    (h₃ : m-z ≤ 2*m-b) : ∃ x : Index m b, count m b x = z :=
  ⟨⟨z-(b-m),by omega⟩,by change b-m+(z-(b-m)) = z; omega⟩

theorem count_injective (m b : ℕ) : Function.Injective (count m b) := by
  intro x y eq
  exact Fin.ext (Nat.add_left_cancel eq)

theorem coefficient_on_support (m b : ℕ) (hb : b ≤ 2*m) (f g : ℕ → ℚ) :
    (W b f * W (2*m-b) g).coeff m =
    ∑ x : Index m b, (b.choose (count m b x):ℚ)*f (count m b x)*
      (((2*m-b).choose (m-count m b x):ℚ)*g (m-count m b x)) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_W]
  symm
  apply sum_of_injOn (count m b) (count_injective m b).injOn
  · intro x _
    exact mem_range.mpr (by have := (count_bounds m b hb x).2.1; omega)
  · intro z hz missing
    rw [mem_range] at hz
    by_cases h₁ : z ≤ b
    · by_cases h₃ : m-z ≤ 2*m-b
      · obtain ⟨x,hx⟩ := exists_count m b z hb h₁ (by omega) h₃
        exact (missing ⟨x,mem_univ _,hx⟩).elim
      · simp [Nat.choose_eq_zero_of_lt (show 2*m-b < m-z by omega)]
    · simp [Nat.choose_eq_zero_of_lt (show b < z by omega)]
  · intros; rfl

private theorem mass_pos (m : ℕ) : (0:ℚ) < (2*m).choose m := by
  exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)

private theorem pair_reflect (m b : ℕ) (hb : b ≤ 2*m) (i j : Index m b) :
    pair m b (2*m-b) i j = (-1:ℚ)^j.val*((2*m).choose m:ℚ)*
      ∑ x, weight m b x*poly m b i x*poly m b j x := by
  rw [pair,coefficient_on_support m b hb,mul_sum]
  apply sum_congr rfl
  intro x _
  have hx := (count_bounds m b hb x).2.1
  simp only [poly,weight,Nat.cast_sub hb,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hx,Hahn.complement]
  field_simp [(mass_pos m).ne']

theorem norm_pos (m b : ℕ) (hb : b ≤ 2*m) (i : Index m b) : 0 < norm m b i := by
  have pos := pair_sign m b (2*m-b) i.val (by omega) (by have := i.isLt; omega)
  rw [pair_reflect m b hb i i,← mul_assoc,← mul_assoc,← mul_pow] at pos
  simp only [neg_mul_neg,one_mul,one_pow] at pos
  exact pos_of_mul_pos_right pos (mass_pos m).le

@[simp] theorem poly_zero (m b : ℕ) (x : Index m b) : poly m b 0 x = 1 := rfl

@[simp] theorem norm_zero (m b : ℕ) (hb : b ≤ 2*m) : norm m b 0 = 1 := by
  have eq := pair_reflect m b hb 0 0
  rw [show (0 : Index m b).val = 0 by rfl,pair_zero_zero m b _ (by omega)] at eq
  change _ = (-1:ℚ)^0*_ * norm m b 0 at eq
  simp only [pow_zero,one_mul] at eq
  exact (mul_left_cancel₀ (mass_pos m).ne' ((mul_one _).trans eq)).symm

private theorem orth_lt (m b : ℕ) (hb : b ≤ 2*m) (i j : Index m b) (hlt : j < i) :
    ∑ x, weight m b x*poly m b i x*poly m b j x = 0 := by
  have hi := i.isLt
  have z := pair_lt m b (2*m-b) i j (by omega) (by omega) hlt
  rw [pair_reflect m b hb i j] at z
  exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) (mass_pos m).ne')

theorem orthogonal (m b : ℕ) (hb : b ≤ 2*m) (i j : Index m b) :
    (∑ x, weight m b x*poly m b i x*poly m b j x) = if i=j then norm m b i else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne,← orth_lt m b hb j i h]
    apply sum_congr rfl
    intros; ring
  · simp [norm]
  · rw [if_neg h.ne',orth_lt m b hb i j h]

theorem independent (m b : ℕ) (hb : b ≤ 2*m) : LinearIndependent ℚ (poly m b) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have eq (x : Index m b) : ∑ i, a i * poly m b i x = 0 := by
    simpa [Finset.sum_apply] using congrFun ha x
  have coeff : a j*norm m b j = 0 := by
    calc
      _ = ∑ i, a i*(if i=j then norm m b i else 0) := by simp
      _ = ∑ i, ∑ x, a i*(weight m b x*poly m b i x*poly m b j x) := by
        simp_rw [←orthogonal m b hb,mul_sum]
      _ = ∑ x, weight m b x*(∑ i, a i*poly m b i x)*poly m b j x := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [mul_sum,sum_mul]
        apply sum_congr rfl
        intros; ring
      _ = 0 := by simp [eq]
  exact (mul_eq_zero.mp coeff).resolve_right (norm_pos m b hb j).ne'

/-- The normalized equality kernel for a single cell. -/
theorem diagonal (m b : ℕ) (hb : b ≤ 2*m) (x y : Index m b) :
    (if x=y then (weight m b x)⁻¹ else 0) =
      ∑ i, (norm m b i)⁻¹ * (poly m b i x * poly m b i y) := by
  classical
  let basis := basisOfPiSpaceOfLinearIndependent (independent m b hb)
  have h : ⇑basis = poly m b := coe_basisOfPiSpaceOfLinearIndependent _
  simpa only [h] using diagonal_of_basis basis (weight m b) (fun z => (weight_pos m b hb z).ne')
    (norm m b) (fun i => (norm_pos m b hb i).ne') (by simpa only [h] using orthogonal m b hb) x y

end Kashyap.Orthogonal

/-! The sign of a product of three Hahn polynomials on the balanced slice. -/
namespace Kashyap.Sign
open Polynomial Finset Sampling Hahn

/-- The sign prescribed by a total degree. -/
def Signed (n : ℕ) (x : ℚ) : Prop :=
  (n % 4 = 0 → 0 ≤ x) ∧ (n % 4 = 2 → x ≤ 0) ∧ (n % 2 = 1 → x = 0)

private theorem signed_zero (n : ℕ) : Signed n 0 := by simp [Signed]
private theorem signed_add {n x y} (hx : Signed n x) (hy : Signed n y) : Signed n (x+y) := by
  exact ⟨fun h => add_nonneg (hx.1 h) (hy.1 h),fun h => add_nonpos (hx.2.1 h) (hy.2.1 h),
    fun h => by rw [hx.2.2 h,hy.2.2 h,add_zero]⟩
private theorem signed_scale {n t x} (ht : 0 ≤ t) (hx : Signed n x) : Signed n (t*x) := by
  exact ⟨fun h => mul_nonneg ht (hx.1 h),fun h => mul_nonpos_of_nonneg_of_nonpos ht (hx.2.1 h),
    fun h => by rw [hx.2.2 h,mul_zero]⟩
private theorem signed_flip {n d x} (hd : d = n+2) (hx : Signed n x) : Signed d (-x) := by
  exact ⟨fun h => neg_nonneg.mpr (hx.2.1 (by omega)),fun h => neg_nonpos.mpr (hx.1 (by omega)),
    fun h => by rw [hx.2.2 (by omega),neg_zero]⟩
private theorem signed_period {n d x} (hd : d = n+4) (hx : Signed n x) : Signed d x := by
  exact ⟨fun h => hx.1 (by omega),fun h => hx.2.1 (by omega),fun h => hx.2.2 (by omega)⟩

noncomputable def block (m a i : ℕ) : ℚ[X] := W a (fun x => H i m a x)
noncomputable def V (m a b c i j k : ℕ) : ℚ :=
  (block m a i * block m b j * block m c k).coeff m

private theorem W_scale (a : ℕ) (t : ℚ) (f : ℕ → ℚ) :
    W a (fun x => t*f x) = C t * W a f := by
  ext x
  simp [mul_left_comm]

private noncomputable def partner (m a b c i j k : ℕ) : ℚ :=
  (b:ℚ)*(block m a i * W (b-1) (fun x => H j (m+1:ℕ) b (x+1:ℕ) - H j (m+1:ℕ) b x) *
    block (m+1) c k).coeff m

private theorem recurrence (m a b c i j k : ℕ) (hc : a+1+b+c=2*(m+1)) :
    V (m+1) (a+1) b c (i+1) j k =
      -((a:ℚ)+1)*(partner m a b c i j k + partner m a c b i k j) := by
  let sizes : Bool → ℕ := fun s => if s then c else b
  let f : Bool → ℕ → ℚ := fun s x => if s then H k (m+1:ℕ) c x else H j (m+1:ℕ) b x
  let q : ℕ → ℚ := fun x => H i m a x
  have eq : (fun x : ℕ => H (i+1) (m+1:ℕ) (a+1:ℕ) x) = Sampling.raise (m+1) (a+1) q := by
    funext x
    cases x <;> simp [Sampling.raise,H,Hahn.raise,q]
  have r := balanced_recurrence m a sizes q f (by simpa [sizes,add_assoc,add_left_comm,add_comm] using hc)
  have er : ({true,false} : Finset Bool).erase false = {true} := by decide
  simp [sizes,f,Fintype.univ_bool,er] at r
  unfold V block
  rw [eq]
  unfold partner block
  dsimp only [q] at *
  simp only [Nat.cast_add_one,neg_add_rev] 
  convert r using 1 <;> ac_rfl

private theorem block_connection (m c k : ℕ) (hk : k ≤ m) :
    block (m+1) c k = C (top k (m+1:ℕ))*block m c k - C (lower k (m+1:ℕ) c)*block m c (k-2) := by
  ext x
  have e := connection k (m+1:ℕ) c (by exact_mod_cast (show k < m+1 by omega)) x
  simp only [Nat.cast_add_one,add_sub_cancel_right] at e
  simp only [block,coeff_W,coeff_sub,coeff_C_mul,Nat.cast_add_one]
  rw [e]
  ring

private theorem partner_succ (m a b c i j k : ℕ) (hk : k ≤ m) :
    partner m a (b+1) c i (j+1) k =
      ((b:ℚ)+1)*((j:ℚ)+1)*(2*((m:ℚ)+1)-j) *
        (top k (m+1:ℕ)*V m a b c i j k - lower k (m+1:ℕ) c*V m a b c i j (k-2)) := by
  have diff : (fun x : ℕ => H (j+1) (m+1:ℕ) (b+1:ℕ) (x+1:ℕ) - H (j+1) (m+1:ℕ) (b+1:ℕ) x) =
      fun x : ℕ => (((j:ℚ)+1)*(2*((m:ℚ)+1)-j))*H j m b x := by
    funext x
    simpa using difference j (m+1:ℕ) (b+1:ℕ) x
  unfold partner
  rw [diff, W_scale,block_connection m c k hk]
  simp only [Nat.add_sub_cancel,Nat.cast_add_one]
  change _ * (block m a i * (C _ * block m b j) * _).coeff m = _
  have distribute (A B D E : ℚ[X]) (t u v : ℚ) :
      A * (C t * B) * (C u * D - C v * E) =
        C t * (C u * (A*B*D) - C v * (A*B*E)) := by ring
  rw [distribute]
  simp only [coeff_C_mul,coeff_sub,V]
  ring

private def Statement (m : ℕ) : Prop :=
  ∀ (a b c i j k : ℕ), a+b+c=2*m → i ≤ a → j ≤ b → k ≤ c → i ≤ m → j ≤ m → k ≤ m →
    Signed (i+j+k) (V m a b c i j k)

private theorem signed_partner {m a b c i j k : ℕ} (ih : Statement m)
    (cap : a+1+b+c=2*(m+1)) (hia : i ≤ a) (hjb : j ≤ b) (hkc : k ≤ c)
    (him : i ≤ m) (hjm : j ≤ m+1) (hki : k ≤ i+1) :
    Signed (i+1+j+k) (-(partner m a b c i j k)) := by
  cases j with
  | zero => simpa [partner,H,W] using signed_zero (i+1+0+k)
  | succ j =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    have hk : k ≤ m := by omega
    have ik := ih a b c i j k (by omega) hia (by omega) hkc him (by omega) hk
    have ik' := ih a b c i j (k-2) (by omega) hia (by omega) (by omega) him (by omega) (by omega)
    have hkm : (k:ℚ) < (m+1:ℕ) := by exact_mod_cast (show k < m+1 by omega)
    have ht := (top_pos (Nat.cast_nonneg (α:=ℚ) k) hkm).le
    have hl := lower_nonneg (show (k:ℚ) ≤ (c:ℚ) by exact_mod_cast hkc) hkm
    have hs : Signed (i+1+(j+1)+k) (lower k (m+1:ℕ) c * V m a b c i j (k-2)) := by
      by_cases h : 2 ≤ k
      · exact signed_scale hl (signed_period (by omega) ik')
      · obtain rfl|rfl : k=0 ∨ k=1 := by omega
        all_goals simpa [lower] using signed_zero _
    have negtop := signed_scale ht (signed_flip (d:=i+1+(j+1)+k) (by omega) ik)
    rw [partner_succ _ _ _ _ _ _ _ hk]
    rw [show -( ((b:ℚ)+1)*((j:ℚ)+1)*(2*((m:ℚ)+1)-j)*
        (top k (m+1:ℕ)*V m a b c i j k - lower k (m+1:ℕ) c*V m a b c i j (k-2))) =
        (((b:ℚ)+1)*((j:ℚ)+1)*(2*((m:ℚ)+1)-j))*
        (top k (m+1:ℕ)*(-V m a b c i j k) + lower k (m+1:ℕ) c*V m a b c i j (k-2)) by ring]
    apply signed_scale _ (signed_add negtop hs)
    have : (j:ℚ) ≤ (m:ℚ) := by exact_mod_cast (show j ≤ m by omega)
    exact mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α:=ℚ) m])

private theorem V_const (m a b c : ℕ) : Signed 0 (V m a b c 0 0 0) := by
  refine ⟨fun _ => ?_,fun h => by omega,fun h => by omega⟩
  unfold V
  have mul_nn (p q : ℚ[X]) (hp : ∀ n,0 ≤ p.coeff n) (hq : ∀ n,0 ≤ q.coeff n) :
      ∀ n,0 ≤ (p*q).coeff n := fun n => by
    rw [coeff_mul]
    exact sum_nonneg fun t _ => mul_nonneg (hp _) (hq _)
  have h (s n : ℕ) : 0 ≤ (block m s 0).coeff n := by simp [block,H]
  exact mul_nn _ _ (mul_nn _ _ (h a) (h b)) (h c) m

private theorem first_largest {m : ℕ} (ih : Statement m) {a b c i j k : ℕ}
    (cap : a+b+c=2*(m+1)) (hia : i ≤ a) (hjb : j ≤ b) (hkc : k ≤ c)
    (him : i ≤ m+1) (hji : j ≤ i) (hki : k ≤ i) : Signed (i+j+k) (V (m+1) a b c i j k) := by
  cases i with
  | zero =>
    obtain rfl : j=0 := by omega
    obtain rfl : k=0 := by omega
    exact V_const ..
  | succ i =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
    have x := signed_partner ih cap (by omega) hjb hkc (by omega) (by omega) hki
    have y := signed_partner (a:=a) (b:=c) (c:=b) (i:=i) (j:=k) (k:=j) ih
      (by omega) (by omega) hkc hjb (by omega) (by omega) hji
    rw [show i+1+k+j=i+1+j+k by omega] at y
    rw [recurrence _ _ _ _ _ _ _ cap,show -((a:ℚ)+1)*(partner m a b c i j k+partner m a c b i k j)=
      ((a:ℚ)+1)*(-partner m a b c i j k + -partner m a c b i k j) by ring]
    exact signed_scale (by positivity) (signed_add x y)

/-- Joint Hahn moments have the sign determined by the total degree modulo four.
Capacity-zero blocks include the cases with fewer than three blocks. -/
theorem vertex_sign (m a b c i j k : ℕ) (cap : a+b+c=2*m) (hia : i ≤ a) (hjb : j ≤ b)
    (hkc : k ≤ c) (him : i ≤ m) (hjm : j ≤ m) (hkm : k ≤ m) : Signed (i+j+k) (V m a b c i j k) := by
  suffices h : ∀ n, Statement n from h m a b c i j k cap hia hjb hkc him hjm hkm
  intro n
  induction n with
  | zero =>
    intro a b c i j k _ _ _ _ h₁ h₂ h₃
    obtain rfl : i=0 := by omega
    obtain rfl : j=0 := by omega
    obtain rfl : k=0 := by omega
    exact V_const ..
  | succ n ih =>
    intro a b c i j k hca ha hb hc hi hj hk
    by_cases h : j ≤ i ∧ k ≤ i
    · exact first_largest ih hca ha hb hc hi h.1 h.2
    by_cases g : k ≤ j
    · have z := first_largest (a:=b) (b:=a) (c:=c) ih (by omega) hb ha hc hj (by omega) g
      simpa [V,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using z
    · have z := first_largest (a:=c) (b:=a) (c:=b) ih (by omega) hc ha hb hk (by omega) (by omega)
      simpa [V,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using z

end Kashyap.Sign

/-! Factor signed local moments across the vertices of a finite bipartite network. -/
namespace Kashyap.Network
open Finset

/-- Coordinates on the edges adjoining a vertex. -/
abbrev Fiber {E V : Type*} (q : E → V) (v : V) := {e : E // q e = v}

def partitionEquiv {E V : Type*} (q : E → V) (X : E → Type*) :
    (∀ e, X e) ≃ (∀ v, ∀ i : Fiber q v, X i.1) where
  toFun x _ i := x i.1
  invFun y e := y (q e) ⟨e,rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext v i
    rcases i with ⟨i,rfl⟩
    rfl

section Partition
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  {X : E → Type*} [∀ e, Fintype (X e)]
  (q : E → V) (w : ∀ v, (∀ i : Fiber q v, X i.1) → ℚ)

noncomputable def law (x : ∀ e, X e) : ℚ :=
  ∏ v, w v (fun i => x i.1)

theorem sum_law : (∑ x, law q w x) = ∏ v, ∑ y, w v y := by
  classical
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (partitionEquiv q X) _ _ (fun _ => rfl)

theorem moment_partition {D : E → Type*} [∀ e, Fintype (D e)]
    (p : ∀ e, D e → X e → ℚ) (d : ∀ e, D e) :
    moment (law q w) p d =
    ∏ v, ∑ y : ∀ i : Fiber q v, X i.1,
      w v y * ∏ i : Fiber q v, p i.1 (d i.1) (y i) := by
  classical
  rw [← sum_law q (fun v y => w v y * ∏ i : Fiber q v, p i.1 (d i.1) (y i))]
  unfold moment
  apply sum_congr rfl
  intro x _
  unfold law
  rw [prod_mul_distrib, Fintype.prod_fiberwise q (fun e => p e (d e) (x e))]
end Partition

def Signed (n : ℕ) (x : ℚ) : Prop :=
  (n % 4 = 0 → 0 ≤ x) ∧ (n % 4 = 2 → x ≤ 0) ∧ (n % 2 = 1 → x = 0)

theorem signed_mul {a b : ℕ} {x y : ℚ} (hx : Signed a x) (hy : Signed b y) :
    Signed (a+b) (x*y) := by
  obtain ⟨ha,ha',hao⟩ := hx
  obtain ⟨hb,hb',hbo⟩ := hy
  by_cases ao : a%2=1
  · simp [Signed,hao ao]
  by_cases bo : b%2=1
  · simp [Signed,hbo bo]
  have ac : a%4=0 ∨ a%4=2 := by omega
  have bc : b%4=0 ∨ b%4=2 := by omega
  rcases ac with ac | ac <;> rcases bc with bc | bc <;> refine ⟨?_,?_,?_⟩
  all_goals intro hn
  all_goals first
    | (exfalso; omega)
    | exact mul_nonneg (ha ac) (hb bc)
    | exact mul_nonneg_of_nonpos_of_nonpos (ha' ac) (hb' bc)
    | exact mul_nonpos_of_nonneg_of_nonpos (ha ac) (hb' bc)
    | exact mul_nonpos_of_nonpos_of_nonneg (ha' ac) (hb bc)

theorem signed_prod {V : Type*} (s : Finset V) (deg : V → ℕ) (f : V → ℚ)
    (h : ∀ v ∈ s, Signed (deg v) (f v)) : Signed (∑ v ∈ s, deg v) (∏ v ∈ s, f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Signed]
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact signed_mul (h a (mem_insert_self ..)) (ih (fun v hv => h v (mem_insert_of_mem hv)))

theorem paired {d : ℕ} {x y : ℚ} (hx : Signed d x) (hy : Signed d y) : 0 ≤ x*y := by
  by_cases odd : d%2=1
  · simp [hx.2.2 odd]
  by_cases four : d%4=0
  · exact mul_nonneg (hx.1 four) (hy.1 four)
  have two : d%4=2 := by omega
  exact mul_nonneg_of_nonpos_of_nonpos (hx.2.1 two) (hy.2.1 two)

theorem signed_moment {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {X D : E → Type*} [∀ e, Fintype (X e)] [∀ e, Fintype (D e)]
    (q : E → V) (w : ∀ v, (∀ i : Fiber q v, X i.1) → ℚ)
    (p : ∀ e, D e → X e → ℚ) (deg : ∀ e, D e → ℕ) (d : ∀ e, D e)
    (h : ∀ v, Signed (∑ i : Fiber q v, deg i.1 (d i.1))
      (∑ y : ∀ i : Fiber q v, X i.1, w v y * ∏ i : Fiber q v, p i.1 (d i.1) (y i))) :
    Signed (∑ e, deg e (d e)) (moment (law q w) p d) := by
  rw [moment_partition, ← Fintype.sum_fiberwise q (fun e => deg e (d e))]
  exact signed_prod univ _ _ (fun v _ => h v)

end Kashyap.Network

/-! Normalization and the sign of local moments at vertices of degree at most three. -/

namespace Kashyap.Vertex

open Finset Polynomial Orthogonal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The distribution of the block counts for a uniform sample of size `m`. -/
noncomputable def localLaw (m : ℕ) (b : V → ℕ) (x : ∀ i, Index m (b i)) : ℚ :=
  (if (∑ i, count m (b i) (x i)) = m then
    ∏ i, ((b i).choose (count m (b i) (x i)) : ℚ)
  else 0) / ((2*m).choose m : ℚ)

private theorem central_pos (m : ℕ) : 0 < ((2*m).choose m : ℚ) :=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))

private theorem law_coeff (m : ℕ) (b : V → ℕ) (f : V → ℕ → ℚ)
    (cap : ∑ i, b i = 2*m) :
    (∑ x : ∀ i, Index m (b i), localLaw m b x * ∏ i, f i (count m (b i) (x i))) =
      (∏ i, Sampling.W (b i) (f i)).coeff m / ((2*m).choose m : ℚ) := by
  rw [Counts.coeff_prod_W m b f cap, sum_div]
  apply sum_congr rfl
  intro x _
  unfold localLaw
  by_cases hx : (∑ i, count m (b i) (x i)) = m <;>
    simp only [Counts.count, count] at hx ⊢
  · simp only [hx, if_true, prod_mul_distrib]
    ring
  · simp [hx]

/-- The sum of the local probabilities is one. -/
theorem law_norm (m : ℕ) (b : V → ℕ) (cap : ∑ i, b i = 2*m) :
    (∑ x, localLaw m b x) = 1 := by
  simpa [Counts.coeff_prod_W_one m b cap, (central_pos m).ne'] using
    law_coeff m b (fun _ _ => 1) cap

private theorem block_zero (m : ℕ) : Sign.block m 0 0 = 1 := by
  simp [Sign.block, Hahn.H, Counts.W_one]

omit [DecidableEq V] in
private theorem padded_sign (m : ℕ) (b d : V → ℕ) (cap : ∑ i, b i = 2*m)
    (small : Fintype.card V ≤ 3) (hd : ∀ i, d i ≤ b i ∧ d i ≤ m) :
    Sign.Signed (∑ i, d i) ((∏ i, Sign.block m (b i) (d i)).coeff m) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := Fin 3) (by simpa using small)
  let b' : Fin 3 → ℕ := Function.extend e b (fun _ => 0)
  let d' : Fin 3 → ℕ := Function.extend e d (fun _ => 0)
  have at_b (i : V) : b' (e i) = b i := e.injective.extend_apply ..
  have at_d (i : V) : d' (e i) = d i := e.injective.extend_apply ..
  have out (i : Fin 3) (hi : i ∉ univ.map e) : b' i = 0 ∧ d' i = 0 := by
    have h : ¬∃ j, e j = i := by simpa using hi
    exact ⟨Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h⟩
  have cap' : ∑ i, b' i = 2*m := by
    rw [← sum_subset (subset_univ (univ.map e)) (fun i _ hi => (out i hi).1),
      sum_map]
    simpa only [at_b] using cap
  have sum_d : (∑ i, d' i) = ∑ i, d i := by
    rw [← sum_subset (subset_univ (univ.map e)) (fun i _ hi => (out i hi).2), sum_map]
    simp only [at_d]
  have prod_block : (∏ i, Sign.block m (b' i) (d' i)) = ∏ i, Sign.block m (b i) (d i) := by
    rw [← prod_subset (subset_univ (univ.map e)), prod_map]
    · simp only [at_b, at_d]
    · intro i _ hi
      rw [(out i hi).1, (out i hi).2, block_zero]
  have hd' (i : Fin 3) : d' i ≤ b' i ∧ d' i ≤ m := by
    by_cases hi : i ∈ univ.map e
    · obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      simpa only [at_b, at_d] using hd j
    · simp [(out i hi).1, (out i hi).2]
  rw [← sum_d, ← prod_block, Fin.sum_univ_three, Fin.prod_univ_three]
  rw [Fin.sum_univ_three] at cap'
  exact Sign.vertex_sign m (b' 0) (b' 1) (b' 2) (d' 0) (d' 1) (d' 2)
    cap' (hd' 0).1 (hd' 1).1 (hd' 2).1 (hd' 0).2 (hd' 1).2 (hd' 2).2

/-- A vertex with at most three blocks has the prescribed Hahn moment sign. -/
theorem law_sign (m : ℕ) (b : V → ℕ) (d : ∀ i, Index m (b i))
    (cap : ∑ i, b i = 2*m) (small : Fintype.card V ≤ 3) :
    Network.Signed (∑ i, (d i).val)
      (∑ x, localLaw m b x * ∏ i, poly m (b i) (d i) (x i)) := by
  have hd (i : V) : (d i).val ≤ b i ∧ (d i).val ≤ m := by
    have h := (d i).isLt
    omega
  change Network.Signed (∑ i, (d i).val)
    (∑ x, localLaw m b x * ∏ i, Hahn.H (d i).val m (b i) (count m (b i) (x i)))
  rw [law_coeff m b (fun i x => Hahn.H (d i).val m (b i) x) cap]
  have h := padded_sign m b (fun i => (d i).val) cap small hd
  exact ⟨fun h₀ => div_nonneg (h.1 h₀) (central_pos m).le,
    fun h₂ => div_nonpos_of_nonpos_of_nonneg (h.2.1 h₂) (central_pos m).le,
    fun h₁ => by
      change (∏ i, Sign.block m (b i) (d i).val).coeff m / _ = 0
      rw [h.2.2 h₁, zero_div]⟩

end Kashyap.Vertex

/-! Transport from a multiset partition to the vertex map of a finite network. -/

namespace Kashyap.Incidence

open scoped BigOperators

/-- The distinct members of a multiset, with the finite type supplied by Mathlib. -/
abbrev Members {E : Type*} (m : Multiset E) := {e : E // e ∈ m}

variable {E : Type*} {T : Multiset (Multiset E)} {U : Multiset E}

theorem mem_total {v : Multiset E} (hTU : T.sum = U) (hv : v ∈ T) {e : E}
    (he : e ∈ v) : e ∈ U := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons]
  exact Multiset.mem_add.mpr (Or.inl he)

private theorem exists_block {e : E} (he : e ∈ T.sum) : ∃ v ∈ T, e ∈ v := by
  induction T using Multiset.induction_on with
  | empty => simp at he
  | cons v T ih =>
    rcases Multiset.mem_add.mp (Multiset.sum_cons v T ▸ he) with hv | ht
    · exact ⟨v, Multiset.mem_cons_self _ _, hv⟩
    · obtain ⟨w, hw, hew⟩ := ih ht
      exact ⟨w, Multiset.mem_cons_of_mem hw, hew⟩

private theorem eq_block_of_mem {v w : Multiset E} {e : E} (hTU : T.sum = U)
    (hU : U.Nodup) (hv : v ∈ T) (hw : w ∈ T) (hev : e ∈ v) (hew : e ∈ w) : v = w := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  rcases Multiset.mem_cons.mp hw with rfl | hw
  · rfl
  · exact (Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hU) hev
      (mem_total rfl hw hew)).elim

theorem block_nodup {v : Multiset E} (hTU : T.sum = U) (hU : U.Nodup) (hv : v ∈ T) :
    v.Nodup := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  exact (Multiset.nodup_add.mp hU).1

theorem blocks_nodup (hTU : T.sum = U) (hU : U.Nodup)
    (hNonempty : ∀ v ∈ T, v ≠ 0) : T.Nodup := by
  subst U
  induction T using Multiset.induction_on with
  | empty => exact Multiset.nodup_zero
  | cons v T ih =>
    rw [Multiset.sum_cons] at hU
    obtain ⟨_, hT, hDisjoint⟩ := Multiset.nodup_add.mp hU
    refine Multiset.nodup_cons.mpr ⟨?_, ih (fun w hw =>
      hNonempty w (Multiset.mem_cons_of_mem hw)) hT⟩
    intro hv
    obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero
      (hNonempty v (Multiset.mem_cons_self _ _))
    exact Multiset.disjoint_left.mp hDisjoint he (mem_total rfl hv he)

/-- Send an edge to a block containing it. A duplicate-free total makes the block unique. -/
noncomputable def endpoint (hTU : T.sum = U) (e : Members U) : Members T :=
  let hex := exists_block (show e.val ∈ T.sum from hTU.symm ▸ e.property)
  ⟨hex.choose, hex.choose_spec.1⟩

theorem mem_endpoint (hTU : T.sum = U) (e : Members U) :
    e.val ∈ (endpoint hTU e).val :=
  (exists_block (show e.val ∈ T.sum from hTU.symm ▸ e.property)).choose_spec.2

theorem mem_iff_endpoint_eq (hTU : T.sum = U) (hU : U.Nodup) (e : Members U)
    (v : Members T) : e.val ∈ v.val ↔ endpoint hTU e = v := by
  constructor
  · intro he
    exact Subtype.ext (eq_block_of_mem hTU hU (endpoint hTU e).property v.property
      (mem_endpoint hTU e) he)
  · rintro rfl
    exact mem_endpoint hTU e

/-- Forgetting the ambient edge subtype identifies each fiber with the members of its block. -/
def fiberEquiv (hTU : T.sum = U) (hU : U.Nodup) (v : Members T) :
    Network.Fiber (endpoint hTU) v ≃ Members v.val where
  toFun e := ⟨e.val.val, (mem_iff_endpoint_eq hTU hU e.val v).mpr e.property⟩
  invFun e :=
    let edge : Members U := ⟨e.val, mem_total hTU v.property e.property⟩
    ⟨edge, (mem_iff_endpoint_eq hTU hU edge v).mp e.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

variable [DecidableEq E]

theorem members_card (m : Multiset E) (hm : m.Nodup) : Fintype.card (Members m) = m.card :=
  Fintype.card_of_subtype (p := fun e => e ∈ m) ⟨m, hm⟩ fun _ => Iff.rfl

theorem members_prod {A : Type*} [CommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∏ i : Members m, f i.val) = (m.map f).prod := by
  rw [Finset.prod_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

theorem members_sum {A : Type*} [AddCommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∑ i : Members m, f i.val) = (m.map f).sum := by
  rw [Finset.sum_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

theorem fiber_sum {A : Type*} [AddCommMonoid A] (hTU : T.sum = U) (hU : U.Nodup)
    (v : Members T) (f : E → A) :
    (∑ i : Network.Fiber (endpoint hTU) v, f i.val.val) = (v.val.map f).sum := by
  rw [← members_sum v.val (block_nodup hTU hU v.property) f]
  exact Fintype.sum_equiv (fiberEquiv hTU hU v) _ _ (fun _ => rfl)

theorem fiber_card (hTU : T.sum = U) (hU : U.Nodup) (v : Members T) :
    Fintype.card (Network.Fiber (endpoint hTU) v) = v.val.card :=
  (Fintype.card_congr (fiberEquiv hTU hU v)).trans
    (members_card _ (block_nodup hTU hU v.property))

theorem vertex_card (hTU : T.sum = U) (hU : U.Nodup) (hNonempty : ∀ v ∈ T, v ≠ 0) :
    Fintype.card (Members T) = T.card :=
  members_card _ (blocks_nodup hTU hU hNonempty)

end Kashyap.Incidence

/-! Feasible counts and repeated enumerations of configurations. -/

namespace Kashyap.Cover

open Finset

/-- A finite enumeration covering all legal configurations gives an upper bound
on their total nonnegative weight, even when a configuration occurs repeatedly. -/
theorem sum_le_of_cover {T Ω : Type*} [Fintype T] [Fintype Ω]
    (legal : T → Prop) [DecidablePred legal] (w : T → ℚ) (f : Ω → T)
    (hw : ∀ x, 0 ≤ w x) (cover : ∀ x, legal x → ∃ i, f i = x) :
    (∑ x, if legal x then w x else 0) ≤ ∑ i, w (f i) := by
  classical
  rw [← Fintype.sum_fiberwise' f w]
  apply sum_le_sum
  intro x _
  split_ifs with hx
  · obtain ⟨i, hi⟩ := cover x hx
    exact single_le_sum (fun _ _ => hw x) (mem_univ (⟨i,hi⟩ : {i // f i = x}))
  · exact sum_nonneg (fun _ _ => hw x)

/-- In a balanced block, a feasible entry lies in the one-edge support. -/
theorem entry_bounds {E : Type*} (t : Multiset E) (m : ℕ) (b z : E → ℕ)
    (hcap : (t.map b).sum = 2*m) (hsel : (t.map z).sum = m)
    (hle : ∀ e ∈ t, z e ≤ b e) {e : E} (he : e ∈ t) :
    b e - m ≤ z e ∧ z e ≤ min (b e) m ∧ b e ≤ 2*m := by
  obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem he
  have hrest : (u.map z).sum ≤ (u.map b).sum :=
    Multiset.sum_map_le_sum_map _ _ (fun j hj => hle j (Multiset.mem_cons_of_mem hj))
  have hsingle := hle e (Multiset.mem_cons_self _ _)
  simp only [Multiset.map_cons, Multiset.sum_cons] at hcap hsel
  omega

theorem exists_entry_index {E : Type*} (t : Multiset E) (m : ℕ) (b z : E → ℕ)
    (hcap : (t.map b).sum = 2*m) (hsel : (t.map z).sum = m)
    (hle : ∀ e ∈ t, z e ≤ b e) {e : E} (he : e ∈ t) :
    ∃ x : Orthogonal.Index m (b e), Orthogonal.count m (b e) x = z e := by
  obtain ⟨hlo, hhi, hb⟩ := entry_bounds t m b z hcap hsel hle he
  exact Orthogonal.exists_count m (b e) (z e) hb (by omega) (by omega) (by omega)

/-- Every product of the binomial-ratio factors has nonnegative weight. -/
theorem ratio_prod_nonneg {E : Type*} (u : Multiset E) (n m : ℕ) (b z : E → ℕ) :
    0 ≤ (u.map fun e => (n.choose m : ℚ) *
      ((b e).choose (z e) : ℚ) / ((n - b e).choose (m - z e) : ℚ)).prod := by
  apply Multiset.prod_nonneg
  intro q hq
  obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp hq
  positivity

end Kashyap.Cover

/-! The balanced matrix inequality in the finite-edge formulation. -/
namespace Kashyap.Graph
open Finset Orthogonal Network

def Margin {E V : Type*} [Fintype E] [DecidableEq V] (q : E → V) (z : E → ℕ) (m : ℕ) : Prop :=
  ∀ v, (∑ i : Fiber q v, z i.1) = m

def value (m b z : ℕ) : ℚ :=
  ((2*m).choose m:ℚ)*(b.choose z:ℚ)/((2*m-b).choose (m-z):ℚ)

section
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

noncomputable def side (m : ℕ) (b : E → ℕ) (q : E → V) (x : ∀ e, Index m (b e)) : ℚ :=
  law q (fun v => Vertex.localLaw m (fun i : Fiber q v => b i.1)) x

private theorem side_sum (m : ℕ) (b : E → ℕ) (q : E → V) (cap : Margin q b (2*m)) :
    (∑ x, side m b q x) = 1 := by
  unfold side
  rw [sum_law]
  simp [Vertex.law_norm m _ (cap _)]

private theorem side_signed (m : ℕ) (b : E → ℕ) (q : E → V) (cap : Margin q b (2*m))
    (small : ∀ v, Fintype.card (Fiber q v) ≤ 3) (d : ∀ e, Index m (b e)) :
    Signed (∑ e, (d e).val) (moment (side m b q) (fun e => poly m (b e)) d) := by
  apply signed_moment q (fun v => Vertex.localLaw m (fun i : Fiber q v => b i.1))
    (fun e => poly m (b e)) (fun _ i => i.val)
  exact fun v => Vertex.law_sign m _ (fun i : Fiber q v => d i.1) (cap v) (small v)

omit [DecidableEq E] in
open Classical in
private theorem side_eq (m : ℕ) (b : E → ℕ) (q : E → V) (x : ∀ e, Index m (b e)) :
    side m b q x =
    (if Margin q (fun e => count m (b e) (x e)) m then
      ∏ e, ((b e).choose (count m (b e) (x e)):ℚ) else 0) /
        ((2*m).choose m:ℚ)^(Fintype.card V) := by
  classical
  unfold side law Vertex.localLaw
  rw [prod_div_distrib]
  simp only [prod_const, card_univ]
  by_cases h : Margin q (fun e => count m (b e) (x e)) m
  · rw [if_pos h]
    simp only [h _, if_true]
    rw [Fintype.prod_fiberwise q (fun e => ((b e).choose (count m (b e) (x e)):ℚ))]
  · rw [if_neg h]
    obtain ⟨v,hv⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ v) (if_neg hv)]

end

private theorem cell_identity (m b : ℕ) (hb : b ≤ 2*m) (x : Index m b) :
    (b.choose (count m b x):ℚ)*(b.choose (count m b x):ℚ)*(weight m b x)⁻¹ =
    value m b (count m b x) := by
  have h := count_bounds m b hb x
  have num : (b.choose (count m b x):ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h.1).ne'
  have den : ((2*m-b).choose (m-count m b x):ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h.2.2).ne'
  have pos : ((2*m).choose m:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show m ≤ 2*m by omega)).ne'
  unfold weight value
  field_simp

open Classical in
theorem bound {E R S : Type*} [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]
    [Fintype S] [DecidableEq S]
    (m : ℕ) (b : E → ℕ) (r : E → R) (s : E → S) (hb : ∀ e, b e ≤ 2*m)
    (hr : Margin r b (2*m)) (hs : Margin s b (2*m))
    (sr : ∀ v, Fintype.card (Fiber r v) ≤ 3) (ss : ∀ v, Fintype.card (Fiber s v) ≤ 3) :
    ((2*m).choose m:ℚ)^(Fintype.card R+Fintype.card S) ≤
      ∑ x : ∀ e, Index m (b e),
        if Margin r (fun e => count m (b e) (x e)) m ∧ Margin s (fun e => count m (b e) (x e)) m
        then ∏ e, value m (b e) (count m (b e) (x e)) else 0 := by
  classical
  let C : ℚ := (2*m).choose m
  have hc : 0 < C := by dsimp [C]; exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)
  have lower := collision_ge_one (side m b r) (side m b s) (fun e => weight m (b e))
    (fun e => poly m (b e)) (fun e i => (norm m (b e) i)⁻¹)
    (fun e i => (inv_pos.mpr (norm_pos m (b e) (hb e) i)).le)
    (fun _ => 0) (side_sum m b r hr) (side_sum m b s hs)
    (fun e => by simp [norm_zero m (b e) (hb e)])
    (fun e => poly_zero m (b e)) (fun e => diagonal m (b e) (hb e))
    (fun d => paired (side_signed m b r hr sr d) (side_signed m b s hs ss d))
  have result := mul_le_mul_of_nonneg_left lower
    (pow_nonneg hc.le (Fintype.card R+Fintype.card S))
  rw [mul_one, mul_sum] at result
  refine result.trans_eq (sum_congr rfl ?_)
  intro x _
  rw [side_eq, side_eq]
  by_cases row : Margin r (fun e => count m (b e) (x e)) m
  · by_cases col : Margin s (fun e => count m (b e) (x e)) m
    · rw [if_pos row, if_pos col, if_pos ⟨row,col⟩]
      let n (e : E) : ℚ := (b e).choose (count m (b e) (x e))
      let t (e : E) : ℚ := (weight m (b e) (x e))⁻¹
      change C^(_+_) * (((∏ e, n e)/C^_) * ((∏ e, n e)/C^_) * ∏ e, t e) = _
      calc
        _ = (∏ e, n e)*(∏ e, n e)*∏ e, t e := by rw [pow_add]; field_simp [hc.ne']
        _ = ∏ e, n e*n e*t e := by simp only [prod_mul_distrib]
        _ = _ := prod_congr rfl (fun e _ => cell_identity m (b e) (hb e) (x e))
    · simp [col]
  · simp [row]

end Kashyap.Graph

/-! The balanced network bound in the exact statement of H1. -/

section H1Glue

open scoped BigOperators

open Kashyap in
private theorem mo_198423_R1_H1 : OMA.R_mo_198423_R1.H1 := by
  classical
  intro m n hm _ hmn E Ω _ R S b f margin legal hRS hnd _ hcap hdeg hfeas hcover
  subst n
  let Edge := Incidence.Members R.sum
  let r := Incidence.endpoint (T := R) (U := R.sum) rfl
  let s := Incidence.endpoint (T := S) (U := R.sum) hRS.symm
  let capacity (e : Edge) := b e.val
  have margin_iff {T : Multiset (Multiset E)} (δ : T.sum = R.sum) (z : E → ℕ) (k : ℕ) :
      Graph.Margin (Incidence.endpoint δ) (fun e => z e.val) k ↔
        ∀ t ∈ T, (t.map z).sum = k := by
    change (∀ v : Incidence.Members T,
      (∑ i : Network.Fiber (Incidence.endpoint δ) v, z i.val.val) = k) ↔ _
    constructor
    · intro h t ht
      exact (Incidence.fiber_sum δ hnd ⟨t, ht⟩ z).symm.trans (h ⟨t, ht⟩)
    · intro h v
      exact (Incidence.fiber_sum δ hnd v z).trans (h v.val v.property)
  have hr : Graph.Margin r capacity (2*m) :=
    (margin_iff rfl b (2*m)).mpr (fun t ht => hcap t (Multiset.mem_add.mpr (Or.inl ht)))
  have hs : Graph.Margin s capacity (2*m) :=
    (margin_iff hRS.symm b (2*m)).mpr (fun t ht => hcap t (Multiset.mem_add.mpr (Or.inr ht)))
  have hb (e : Edge) : capacity e ≤ 2*m := by
    have hv := hcap (r e).val (Multiset.mem_add.mpr (Or.inl (r e).property))
    obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem (Incidence.mem_endpoint rfl e)
    change ((r e).val.map b).sum = 2*m at hv
    rw [hu, Multiset.map_cons, Multiset.sum_cons] at hv
    exact (Nat.le_add_right _ _).trans (le_of_eq hv)
  have sr (v : Incidence.Members R) : Fintype.card (Network.Fiber r v) ≤ 3 :=
    (Incidence.fiber_card rfl hnd v).trans_le (hdeg v.val (Multiset.mem_add.mpr (Or.inl v.property)))
  have ss (v : Incidence.Members S) : Fintype.card (Network.Fiber s v) ≤ 3 :=
    (Incidence.fiber_card hRS.symm hnd v).trans_le (hdeg v.val (Multiset.mem_add.mpr (Or.inr v.property)))
  have nonempty (t : Multiset E) (ht : t ∈ R + S) : t ≠ 0 := by
    intro hz
    have h := hcap t ht
    change (t.map b).sum = 2*m at h
    simp only [hz, Multiset.map_zero, Multiset.sum_zero] at h
    omega
  have cardR : Fintype.card (Incidence.Members R) = R.card :=
    Incidence.vertex_card rfl hnd (fun v hv => nonempty v (Multiset.mem_add.mpr (Or.inl hv)))
  have cardS : Fintype.card (Incidence.Members S) = S.card :=
    Incidence.vertex_card hRS.symm hnd (fun v hv => nonempty v (Multiset.mem_add.mpr (Or.inr hv)))
  let Config := ∀ e : Edge, Orthogonal.Index m (capacity e)
  let counts (x : Config) (e : Edge) := Orthogonal.count m (capacity e) (x e)
  let valid (x : Config) := Graph.Margin r (counts x) m ∧ Graph.Margin s (counts x) m
  let weight (x : Config) := ∏ e : Edge, Graph.value m (capacity e) (counts x e)
  have weight_nonneg (x : Config) : 0 ≤ weight x := by
    apply Finset.prod_nonneg
    intro e _
    unfold Graph.value
    positivity
  have represent (i : Ω) (e : Edge) : ∃ x : Orthogonal.Index m (capacity e),
      Orthogonal.count m (capacity e) x = f i e.val := by
    have hv : (r e).val ∈ R + S := Multiset.mem_add.mpr (Or.inl (r e).property)
    exact Cover.exists_entry_index _ m b (f i) (hcap _ hv) ((hfeas i).1 _ hv)
      (fun j hj => (hfeas i).2 j (Incidence.mem_total rfl (r e).property hj))
      (Incidence.mem_endpoint rfl e)
  let enumerate (i : Ω) : Config := fun e => (represent i e).choose
  have enum_counts (i : Ω) (e : Edge) : counts (enumerate i) e = f i e.val :=
    (represent i e).choose_spec
  have covers (x : Config) (hx : valid x) : ∃ i, enumerate i = x := by
    let z (e : E) := if he : e ∈ R.sum then counts x ⟨e, he⟩ else 0
    have hz (e : Edge) : z e.val = counts x e := by simp [z, e.property]
    have hz' : (fun e : Edge => z e.val) = counts x := funext hz
    have hlegal : legal z := by
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases Multiset.mem_add.mp ht with ht | ht
        · have h : Graph.Margin r (fun e => z e.val) m := hz'.symm ▸ hx.1
          exact (margin_iff rfl z m).mp h t ht
        · have h : Graph.Margin s (fun e => z e.val) m := hz'.symm ▸ hx.2
          exact (margin_iff hRS.symm z m).mp h t ht
      · intro e he
        rw [hz ⟨e, he⟩]
        exact (Orthogonal.count_bounds m (b e) (hb ⟨e, he⟩) (x ⟨e, he⟩)).1
    obtain ⟨i, hi⟩ := hcover z hlegal
    refine ⟨i, funext fun e => Orthogonal.count_injective m (capacity e) ?_⟩
    exact (enum_counts i e).trans ((hi e.val e.property).trans (hz e))
  have bound := Graph.bound m capacity r s hb hr hs sr ss
  rw [cardR, cardS] at bound
  refine bound.trans ((Cover.sum_le_of_cover valid weight enumerate weight_nonneg covers).trans_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  change (∏ e : Edge, Graph.value m (capacity e) (counts (enumerate i) e)) = _
  simp only [enum_counts, capacity]
  exact Incidence.members_prod R.sum hnd (fun e => Graph.value m (b e) (f i e))

end H1Glue

-- Credit: @Qwert-ly

/-!
# Two selections in a bipartite incidence network

The initial bound, the scalar elimination of a field, the determinant
lemma and the incidence conversion are from the slot contraction argument
of @Qwert-ly. The normalization and binary capacity argument build on
the desk notes of @yxchen-leo. The passage from multisets to finite
edge types adapts @edjez's balanced proof.

For two selections we sum over the old bits of an edge by their count.
The two-copy argument below encodes paths by their pairs of ends. Gluing
two ends shortens a path, or closes it. The resulting sign inequality
and a deletion induction at one vertex supply all the local comparisons.
-/

namespace TwoSelection

open Finset
open scoped BigOperators Classical

noncomputable section

/-! The initial bound with an arbitrary field. -/

set_option maxHeartbeats 1000000 in
private theorem split_choices {I V : Type} [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] (r : I → V) (m : V → ℕ)
    (f : V → Finset I → ℝ) :
    (∑ A ∈ (univ : Finset (Finset I)) with (∀ v, #{i ∈ A | r i = v} = m v),
      ∏ v, f v (A.filter fun i => r i = v)) =
    ∏ v, ∑ B ∈ (univ.filter fun i => r i = v).powersetCard (m v), f v B := by
  let φ (A : Finset I) (v : V) := A.filter fun i => r i = v
  let F (v : V) := (univ.filter fun i => r i = v).powersetCard (m v)
  rw [Finset.prod_univ_sum (κ := fun _ => Finset I) F f]
  refine Finset.sum_bij (fun A _ => φ A) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A ha
    apply Fintype.mem_piFinset.mpr
    intro v
    exact mem_powersetCard.mpr ⟨filter_subset_filter _ (subset_univ A),
      (mem_filter.mp ha).2 v⟩
  · intro A _ B _ h
    ext i
    have he := congrArg (fun t : Finset I => i ∈ t) (congrFun h (r i))
    simpa [φ] using Iff.of_eq he
  · intro g hg
    have mem (v : V) : g v ∈ F v := Fintype.mem_piFinset.mp hg v
    let A := univ.biUnion g
    have part (v : V) : φ A v = g v := by
      ext i
      constructor
      · intro h
        obtain ⟨hi, hri⟩ := mem_filter.mp h
        obtain ⟨w, _, hw⟩ := mem_biUnion.mp hi
        have he := (mem_filter.mp ((mem_powersetCard.mp (mem w)).1 hw)).2
        have hwv : w = v := he.symm.trans hri
        simpa only [hwv] using hw
      · intro hi
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨v, mem_univ v, hi⟩,
          (mem_filter.mp ((mem_powersetCard.mp (mem v)).1 hi)).2⟩
    refine ⟨A, mem_filter.mpr ⟨mem_univ _, ?_⟩, funext part⟩
    intro v
    exact (congrArg Finset.card (part v)).trans (mem_powersetCard.mp (mem v)).2

set_option maxHeartbeats 1000000 in
private theorem one_block {I : Type} [DecidableEq I] (M N : ℕ)
    (hm : 0 < M) (hmn : M ≤ N) (U : Finset I) (hu : U.card = N) (z : I → ℝ) :
    (N.choose M : ℝ) * Real.exp ((((N-1).choose (M-1) : ℝ) / (N.choose M : ℝ)) *
        ∑ i ∈ U, z i) ≤
      ∑ A ∈ U.powersetCard M, Real.exp (∑ i ∈ A, z i) := by
  let L := (((N-1).choose (M-1) : ℝ) / (N.choose M : ℝ)) * ∑ i ∈ U, z i
  have count (i : I) (hi : i ∈ U) :
      #((U.powersetCard M).filter fun A => i ∈ A) = (N-1).choose (M-1) := by
    simpa [hu] using card_filter_powersetCard_subset ({i} : Finset I) U M
      (singleton_subset_iff.mpr hi) (by rw [card_singleton]; omega)
  have tot : (∑ A ∈ U.powersetCard M, ∑ i ∈ A, z i) = (N.choose M : ℝ) * L := by
    calc
      _ = ∑ A ∈ U.powersetCard M, ∑ i ∈ U, if i ∈ A then z i else 0 := by
        apply sum_congr rfl
        intro A hA
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hA).1]
      _ = ((N-1).choose (M-1) : ℝ) * ∑ i ∈ U, z i := by
        rw [sum_comm, mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [← sum_filter, sum_const, nsmul_eq_mul, count i hi]
      _ = _ := by
        have hc : (N.choose M : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmn).ne'
        dsimp only [L]
        field_simp
  have lower (A : Finset I) :
      ((∑ i ∈ A, z i) - L + 1) * Real.exp L ≤ Real.exp (∑ i ∈ A, z i) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((∑ i ∈ A, z i) - L))
      (Real.exp_pos L).le
    rwa [← Real.exp_add, sub_add_cancel] at h
  have t := sum_le_sum (s := U.powersetCard M) (fun A _ => lower A)
  rw [← sum_mul, sum_add_distrib, sum_sub_distrib, tot, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, card_powersetCard, hu, sub_self, zero_add, mul_one] at t
  exact t

set_option maxHeartbeats 1000000 in
private theorem initial_side {I V : Type} [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] (M N : ℕ) (hm : 0 < M) (hmn : M ≤ N)
    (r : I → V) (hr : ∀ v, #{i | r i = v} = N) (z : I → ℝ) :
    (N.choose M : ℝ) ^ Fintype.card V *
      Real.exp ((((N-1).choose (M-1) : ℝ) / (N.choose M : ℝ)) * ∑ i, z i) ≤
      ∑ A ∈ (univ : Finset (Finset I)) with (∀ v, #{i ∈ A | r i = v} = M),
        Real.exp (∑ i ∈ A, z i) := by
  let c : ℝ := ((N-1).choose (M-1) : ℝ) / (N.choose M : ℝ)
  let U (v : V) := univ.filter fun i => r i = v
  let f (_ : V) (A : Finset I) := Real.exp (∑ i ∈ A, z i)
  calc
    _ = ∏ v, (N.choose M : ℝ) * Real.exp (c * ∑ i ∈ U v, z i) := by
      rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, ← mul_sum]
      unfold U
      rw [Finset.sum_fiberwise]
    _ ≤ ∏ v, ∑ A ∈ (U v).powersetCard M, f v A :=
      prod_le_prod (fun _ _ => mul_nonneg (by positivity) (Real.exp_pos _).le)
        (fun v _ => one_block M N hm hmn _ (hr v) z)
    _ = _ := by
      rw [← split_choices r (fun _ => M) f]
      apply sum_congr rfl
      intro A _
      unfold f
      rw [← Real.exp_sum, Finset.sum_fiberwise]

set_option maxHeartbeats 1000000 in
private theorem initial_pair {I R S : Type} [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (M N : ℕ) (hm : 0 < M) (hmn : M ≤ N)
    (r : I → R) (s : I → S) (hr : ∀ v, #{i | r i = v} = N)
    (hs : ∀ v, #{i | s i = v} = N) (z : I → ℝ) :
    (N.choose M : ℝ) ^ (Fintype.card R + Fintype.card S) ≤
      ∑ p ∈ (univ : Finset (Finset I × Finset I)) with
        ((∀ v, #{i ∈ p.1 | r i = v} = M) ∧ (∀ v, #{i ∈ p.2 | s i = v} = M)),
          Real.exp ((∑ i ∈ p.1, z i) - ∑ i ∈ p.2, z i) := by
  let A := (univ : Finset (Finset I)).filter fun a => ∀ v, #{i ∈ a | r i = v} = M
  let B := (univ : Finset (Finset I)).filter fun a => ∀ v, #{i ∈ a | s i = v} = M
  have eq : ((univ : Finset (Finset I × Finset I)).filter fun p =>
      (∀ v, #{i ∈ p.1 | r i = v} = M) ∧ (∀ v, #{i ∈ p.2 | s i = v} = M)) =
      A ×ˢ B := by ext p; simp [A, B]
  have h := mul_le_mul (initial_side M N hm hmn r hr z)
    (initial_side M N hm hmn s hs (fun i => -z i))
    (by positivity) (sum_nonneg fun _ _ => (Real.exp_pos _).le)
  rw [eq, sum_product, pow_add]
  simp only [sum_neg_distrib, mul_neg] at h
  rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
    Finset.sum_mul_sum] at h
  refine h.trans_eq ?_
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [← Real.exp_add, sub_eq_add_neg]

/-! Removing a single field. An infimum need not be attained. -/

private theorem eliminate_field (K L B C X Y : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hdet : B*C ≤ X*Y)
    (h : ∀ t : ℝ, K ≤ L + B * Real.exp t + C * Real.exp (-t)) :
    K ≤ L + X + Y := by
  have h' (t : ℝ) (ht : 0 < t) : K ≤ L + B*t + C/t := by
    simpa only [Real.exp_neg, Real.exp_log ht, div_eq_mul_inv] using h (Real.log t)
  by_contra! hbad
  let ε := (K - (L + X + Y)) / 2
  have hp : 0 < ε := by dsimp [ε]; linarith
  rcases hB.eq_or_lt with hb | hb
  · have ht : 0 < (C+1) / ε := by positivity
    have hc : C / ((C+1) / ε) ≤ ε := by
      apply (div_le_iff₀ ht).mpr
      rw [mul_div_cancel₀ _ hp.ne']
      linarith
    have hi := h' _ ht
    rw [← hb, zero_mul] at hi
    dsimp [ε] at *
    linarith
  · have ht : 0 < (X+ε) / B := by positivity
    have hc : C / ((X+ε) / B) ≤ Y := by
      apply (div_le_iff₀ ht).mpr
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hb).mpr
      nlinarith only [hdet, mul_nonneg hp.le hY]
    have hi := h' _ ht
    rw [mul_div_cancel₀ _ hb.ne'] at hi
    dsimp [ε] at *
    linarith

/-! The determinant after forgetting a bit. -/

/-- Two diagonal comparisons and two cross comparisons control the
determinant of the sum. All arguments are allowed to vanish. -/
private theorem merge_minors (a b c d e f g k : ℝ)
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (h0 : b*c ≤ a*d) (h1 : f*g ≤ e*k)
    (h2 : b*g ≤ d*e) (h3 : c*f ≤ d*e) :
    (b+f)*(c+g) ≤ (a+e)*(d+k) := by
  have cross : b*g+c*f ≤ a*k+d*e := by
    rcases (mul_nonneg hd he).eq_or_lt with h | h
    · exact (add_le_add (h2.trans_eq h.symm) h3).trans
        (add_le_add (mul_nonneg ha hk) le_rfl)
    have hm : b*c*(f*g) ≤ a*d*(e*k) := mul_le_mul h0 h1 (mul_nonneg hf hg) (mul_nonneg ha hd)
    have hq := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)
    apply (mul_le_mul_iff_right₀ h).mp
    apply sub_nonneg.mp
    calc
      0 ≤ (d*e-b*g)*(d*e-c*f) + (a*d*(e*k)-b*c*(f*g)) :=
        add_nonneg hq (sub_nonneg.mpr hm)
      _ = d*e*(a*k+d*e) - d*e*(b*g+c*f) := by ring
  calc
    (b+f)*(c+g) = b*c + f*g + (b*g+c*f) := by ring
    _ ≤ a*d + e*k + (a*k+d*e) := add_le_add (add_le_add h0 h1) cross
    _ = _ := by ring

/-! ## Pairings and their ends

A color has been reversed on one side of the bipartition. Thus a vertex
pair and a gluing both require different colors. A constant function
leaves all its arguments unpaired. -/

private abbrev Paint := ℕ → Bool

private def bar (i j : ℕ) (f : Paint → ℝ) (x : Paint) : ℝ :=
  if x i = x j then 0 else f x

private inductive Wind : Finset ℕ → (Paint → ℝ) → Prop
  | weight (s : Finset ℕ) (r : ℝ) (hr : 0 ≤ r) : Wind s (fun _ => r)
  | plus {s : Finset ℕ} {f g : Paint → ℝ} (hf : Wind s f) (hg : Wind s g) :
      Wind s (fun x => f x + g x)
  | bond {s : Finset ℕ} {f : Paint → ℝ} (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s)
      (hij : i ≠ j) (hf : Wind ((s.erase i).erase j) f) : Wind s (bar i j f)

section Wiring

variable {s t : Finset ℕ} {f g : Paint → ℝ}

private theorem Wind.pos (h : Wind s f) (x : Paint) : 0 ≤ f x := by
  induction h with
  | weight _ _ hr => exact hr
  | plus _ _ ih ig => exact add_nonneg ih ig
  | bond i j _ _ _ _ ih =>
    unfold bar
    split
    · exact le_rfl
    · exact ih

private theorem Wind.dep (h : Wind s f) {x y : Paint}
    (he : ∀ i ∈ s, x i = y i) : f x = f y := by
  induction h with
  | weight => rfl
  | plus _ _ ih ig => exact congrArg₂ (· + ·) (ih he) (ig he)
  | bond i j hi hj _ _ ih =>
    have sub := ih fun k hk => he k (mem_of_mem_erase (mem_of_mem_erase hk))
    unfold bar
    rw [he i hi, he j hj, sub]

private theorem Wind.scale (h : Wind s f) (a : ℝ) (ha : 0 ≤ a) :
    Wind s (fun x => a * f x) := by
  induction h with
  | weight s r hr => exact Wind.weight s _ (mul_nonneg ha hr)
  | plus _ _ ih ig => simpa only [mul_add] using Wind.plus ih ig
  | @bond s f i j hi hj hij _ ih =>
    have eq : (fun x => a * bar i j f x) = bar i j (fun x => a * f x) := by
      funext x
      by_cases he : x i = x j <;> simp [bar, he]
    rw [eq]
    exact Wind.bond i j hi hj hij ih

private theorem Wind.pull (h : Wind s f) (u : ℕ → ℕ) :
    ∀ t : Finset ℕ, (∀ i ∈ s, u i ∈ t) →
    (∀ i ∈ s, ∀ j ∈ s, u i = u j → i = j) →
    Wind t (fun x => f (fun i => x (u i))) := by
  induction h with
  | weight _ _ hr => exact fun t _ _ => Wind.weight t _ hr
  | plus _ _ ih ig => exact fun t hm hin => Wind.plus (ih t hm hin) (ig t hm hin)
  | @bond s f i j hi hj hij _ ih =>
    intro t hm hin
    have ne : u i ≠ u j := fun e => hij (hin i hi j hj e)
    refine Wind.bond (f := fun x => f (fun k => x (u k))) (u i) (u j)
      (hm i hi) (hm j hj) ne (ih ((t.erase (u i)).erase (u j)) ?_ ?_)
    · intro k hk
      obtain ⟨kj, hk⟩ := mem_erase.mp hk
      obtain ⟨ki, hk⟩ := mem_erase.mp hk
      exact mem_erase.mpr ⟨fun e => kj (hin k hk j hj e),
        mem_erase.mpr ⟨fun e => ki (hin k hk i hi e), hm k hk⟩⟩
    · intro a ha b hb
      exact hin a (mem_of_mem_erase (mem_of_mem_erase ha))
        b (mem_of_mem_erase (mem_of_mem_erase hb))

private theorem Wind.enlarge (h : Wind s f) (hs : s ⊆ t) : Wind t f :=
  h.pull (fun i => i) t (fun _ hi => hs hi) (fun _ _ _ _ e => e)

private theorem Wind.times (h : Wind s f) (hg : Wind t g) (hd : Disjoint s t) :
    Wind (s ∪ t) (fun x => f x * g x) := by
  induction h with
  | weight _ r hr =>
    exact (hg.scale r hr).enlarge (fun _ hi => mem_union.mpr (Or.inr hi))
  | plus _ _ ih ik =>
    simpa only [add_mul] using Wind.plus (ih hd) (ik hd)
  | @bond s f i j hi hj hij _ ih =>
    have hd' : Disjoint ((s.erase i).erase j) t :=
      disjoint_left.mpr fun _ hk => disjoint_left.mp hd
        (mem_of_mem_erase (mem_of_mem_erase hk))
    have sub : ((s.erase i).erase j) ∪ t ⊆ ((s ∪ t).erase i).erase j := by
      intro k hk
      rcases mem_union.mp hk with hks | hkt
      · obtain ⟨kj,hks⟩ := mem_erase.mp hks
        obtain ⟨ki,hks⟩ := mem_erase.mp hks
        exact mem_erase.mpr ⟨kj,mem_erase.mpr ⟨ki,mem_union.mpr (Or.inl hks)⟩⟩
      · have ki : k ≠ i := fun e => disjoint_left.mp hd (e ▸ hi) hkt
        have kj : k ≠ j := fun e => disjoint_left.mp hd (e ▸ hj) hkt
        exact mem_erase.mpr ⟨kj,mem_erase.mpr ⟨ki,mem_union.mpr (Or.inr hkt)⟩⟩
    have eq : (fun x => bar i j f x * g x) = bar i j (fun x => f x * g x) := by
      funext x
      by_cases he : x i = x j <;> simp [bar, he]
    rw [eq]
    exact Wind.bond i j (mem_union.mpr (Or.inl hi)) (mem_union.mpr (Or.inl hj))
      hij ((ih hd').enlarge sub)

private theorem Wind.compare (h : Wind s f) (i j : ℕ) (hs : s ⊆ {i,j})
    (x y : Paint) (he : x i = x j) : f x ≤ f y := by
  induction h with
  | weight => exact le_rfl
  | plus _ _ ih ik => exact add_le_add (ih hs) (ik hs)
  | bond a b ha hb hab hf _ =>
    have hconst (k) (hk : k ∈ ({i,j} : Finset ℕ)) : x k = x j := by
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact he
      · rfl
    have eq := (hconst a (hs ha)).trans (hconst b (hs hb)).symm
    rw [bar, if_pos eq]
    exact (Wind.bond a b ha hb hab hf).pos y

private def put (x : Paint) (i : ℕ) (b : Bool) : Paint :=
  fun k => if k = i then b else x k

private def dropEnd (i : ℕ) (f : Paint → ℝ) (x : Paint) : ℝ :=
  f (put x i false) + f (put x i true)

private def seam (i j : ℕ) (f : Paint → ℝ) (x : Paint) : ℝ :=
  f (put (put x i false) j true) + f (put (put x i true) j false)

private theorem bar_rev (i j : ℕ) (f : Paint → ℝ) : bar i j f = bar j i f := by
  funext x
  by_cases he : x i = x j
  · simp [bar, he]
  · simp [bar, he, Ne.symm he]

private theorem seam_rev {i j : ℕ} (hne : i ≠ j) (f : Paint → ℝ) :
    seam i j f = seam j i f := by
  have comm (x : Paint) (a b : Bool) :
      put (put x i a) j b = put (put x j b) i a := by
    funext k
    by_cases h : k = i
    · subst k
      simp [put, hne]
    · simp [put, h]
  funext x
  unfold seam
  rw [comm, comm x true false, add_comm]

private theorem drop_bar {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (hf : Wind ((s.erase i).erase j) f) :
    Wind (s.erase i) (dropEnd i (bar i j f)) := by
  have eq : dropEnd i (bar i j f) = f := by
    funext x
    have d (b : Bool) : f (put x i b) = f x := by
      refine hf.dep fun k hk => ?_
      exact if_neg (mem_erase.mp (mem_erase.mp hk).2).1
    unfold dropEnd bar
    rw [d, d]
    cases hx : x j <;> simp [put, hne.symm, hx]
  rw [eq]
  exact hf.enlarge (erase_subset _ _)

private theorem Wind.drop (h : Wind s f) (i : ℕ) : Wind (s.erase i) (dropEnd i f) := by
  induction h with
  | weight _ r hr => exact Wind.weight _ _ (add_nonneg hr hr)
  | @plus s f g _ _ ih ik =>
    have eq : dropEnd i (fun x => f x + g x) =
        fun x => dropEnd i f x + dropEnd i g x := by
      funext x
      unfold dropEnd
      ring
    rw [eq]
    exact Wind.plus ih ik
  | @bond s f a b ha hb hab hf ih =>
    by_cases hai : a = i
    · subst a
      exact drop_bar ha hb hab hf
    by_cases hbi : b = i
    · subst b
      rw [bar_rev]
      exact drop_bar hb ha hab.symm (by rw [erase_right_comm]; exact hf)
    have eq : dropEnd i (bar a b f) = bar a b (dropEnd i f) := by
      funext x
      have da (c : Bool) : put x i c a = x a := if_neg hai
      have db (c : Bool) : put x i c b = x b := if_neg hbi
      by_cases hab' : x a = x b <;> simp [dropEnd, bar, da, db, hab']
    rw [eq]
    refine Wind.bond a b (mem_erase.mpr ⟨hai,ha⟩) (mem_erase.mpr ⟨hbi,hb⟩) hab ?_
    apply ih.enlarge
    intro k hk
    simp only [mem_erase] at hk ⊢
    tauto

/-- If an end is paired, gluing transports its partner to the other
argument. If those arguments were partners, both colors are possible. -/
private theorem seam_bar {i j k : ℕ} (hi : i ∈ s) (hk : k ∈ s)
    (hik : i ≠ k) (hij : i ≠ j) (hf : Wind ((s.erase i).erase k) f) :
    Wind ((s.erase i).erase j) (seam i j (bar i k f)) := by
  by_cases hkj : k = j
  · subst k
    have eq : seam i j (bar i j f) = fun x => f x + f x := by
      funext x
      have hd (a b : Bool) : f (put (put x i a) j b) = f x := by
        refine hf.dep fun l hl => ?_
        obtain ⟨lj,hl⟩ := mem_erase.mp hl
        have li := (mem_erase.mp hl).1
        simp [put, lj, li]
      unfold seam bar
      rw [hd, hd]
      simp [put, hij]
    rw [eq]
    exact Wind.plus hf hf
  let u (l : ℕ) := if l = j then k else l
  have hm (l) (hl : l ∈ (s.erase i).erase k) : u l ∈ (s.erase i).erase j := by
    obtain ⟨_,hl⟩ := mem_erase.mp hl
    by_cases h : l = j
    · simp only [u, if_pos h]
      exact mem_erase.mpr ⟨hkj,mem_erase.mpr ⟨hik.symm,hk⟩⟩
    · simp only [u, if_neg h]
      exact mem_erase.mpr ⟨h,hl⟩
  have hin (l) (hl : l ∈ (s.erase i).erase k)
      (m) (hm' : m ∈ (s.erase i).erase k) (e : u l = u m) : l = m := by
    have lk := (mem_erase.mp hl).1
    have mk := (mem_erase.mp hm').1
    by_cases lj : l = j
    · by_cases mj : m = j
      · exact lj.trans mj.symm
      · have bad : k = m := by simpa only [u, if_pos lj, if_neg mj] using e
        exact (mk bad.symm).elim
    · by_cases mj : m = j
      · have bad : l = k := by simpa only [u, if_neg lj, if_pos mj] using e
        exact (lk bad).elim
      · simpa only [u, if_neg lj, if_neg mj] using e
  have eq : seam i j (bar i k f) = fun x => f (fun l => x (u l)) := by
    funext x
    have hd (a b : Bool) (hb : x k = b) :
        f (put (put x i a) j b) = f (fun l => x (u l)) := by
      refine hf.dep fun l hl => ?_
      have li := (mem_erase.mp (mem_erase.mp hl).2).1
      by_cases lj : l = j <;> simp [put, li, lj, u, hb]
    have vi (a b : Bool) : put (put x i a) j b i = a := by simp [put, hij]
    have vk (a b : Bool) : put (put x i a) j b k = x k := by simp [put, hkj, hik.symm]
    unfold seam bar
    simp only [vi, vk]
    cases hx : x k
    · simpa using hd true false hx
    · simpa using hd false true hx
  rw [eq]
  exact hf.pull u ((s.erase i).erase j) hm hin

private theorem Wind.glue (h : Wind s f) (i j : ℕ) (hne : i ≠ j) :
    Wind ((s.erase i).erase j) (seam i j f) := by
  induction h with
  | weight _ r hr => exact Wind.weight _ _ (add_nonneg hr hr)
  | @plus s f g _ _ ih ik =>
    have eq : seam i j (fun x => f x + g x) =
        fun x => seam i j f x + seam i j g x := by
      funext x
      unfold seam
      ring
    rw [eq]
    exact Wind.plus ih ik
  | @bond s f a b ha hb hab hf ih =>
    have hf' : Wind ((s.erase b).erase a) f := by rw [erase_right_comm]; exact hf
    by_cases hai : a = i
    · subst a
      exact seam_bar ha hb hab hne hf
    by_cases hbi : b = i
    · subst b
      rw [bar_rev]
      exact seam_bar hb ha hab.symm hne hf'
    by_cases haj : a = j
    · subst a
      rw [seam_rev hne, erase_right_comm]
      exact seam_bar ha hb hab hne.symm hf
    by_cases hbj : b = j
    · subst b
      rw [seam_rev hne, erase_right_comm, bar_rev]
      exact seam_bar hb ha hab.symm hne.symm hf'
    have eq : seam i j (bar a b f) = bar a b (seam i j f) := by
      funext x
      have da (c d : Bool) : put (put x i c) j d a = x a := by simp [put, hai, haj]
      have db (c d : Bool) : put (put x i c) j d b = x b := by simp [put, hbi, hbj]
      by_cases hab' : x a = x b <;> simp [seam, bar, da, db, hab']
    rw [eq]
    refine Wind.bond a b (by simp [mem_erase, hai, haj, ha])
      (by simp [mem_erase, hbi, hbj, hb]) hab ?_
    apply ih.enlarge
    intro k hk
    simp only [mem_erase] at hk ⊢
    tauto

end Wiring

/-! ## The three count weights of one edge -/

private def w0 (N c : ℕ) : ℝ := (N.choose 2 : ℝ) / ((N-c).choose 2 : ℝ)
private def w1 (N c : ℕ) : ℝ := (N.choose 2 : ℝ) * c / ((N-c : ℕ) : ℝ)
private def w2 (N c : ℕ) : ℝ := (N.choose 2 : ℝ) * (c.choose 2 : ℝ)

private theorem w0_nn (N c : ℕ) : 0 ≤ w0 N c := by unfold w0; positivity
private theorem w1_nn (N c : ℕ) : 0 ≤ w1 N c := by unfold w1; positivity
private theorem w2_nn (N c : ℕ) : 0 ≤ w2 N c := by unfold w2; positivity

private def rate (n : ℕ) : ℝ := ((n : ℝ) - 1) / n
private def ratio (N c : ℕ) : ℝ := rate c / rate (N-c)
private def liftWt (N c : ℕ) : ℝ := Real.sqrt (2 * ratio N c)

private theorem rate_nn (n : ℕ) : 0 ≤ rate n := by
  by_cases h : n = 0
  · simp [rate, h]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  unfold rate
  exact div_nonneg (sub_nonneg.mpr hn) (by positivity)

private theorem rate_mono {a b : ℕ} (hab : a ≤ b) : rate a ≤ rate b := by
  by_cases h : a = 0
  · simpa [rate, h] using rate_nn b
  have ha : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  unfold rate
  apply (div_le_div_iff₀ ha hb).mpr
  rw [sub_mul, sub_mul, one_mul, one_mul, mul_comm (a : ℝ) (b : ℝ)]
  linarith only [show (a : ℝ) ≤ b by exact_mod_cast hab]

private theorem ratio_nn (N c : ℕ) : 0 ≤ ratio N c :=
  div_nonneg (rate_nn _) (rate_nn _)

private theorem ratio_cancel (N c : ℕ) : ratio N c * rate (N-c) ≤ rate c := by
  by_cases h : rate (N-c) = 0
  · rw [h, mul_zero]
    exact rate_nn _
  exact le_of_eq (div_mul_cancel₀ _ h)

private theorem ratio_le (N c : ℕ) : ratio N c ≤ 2 := by
  by_cases hn : 2 ≤ N-c
  · have hh : 1/2 ≤ rate (N-c) := by
      calc
        (1 : ℝ) / 2 = rate 2 := by norm_num [rate]
        _ ≤ _ := rate_mono hn
    have hu : rate c ≤ 1 := by
      by_cases hc : c = 0
      · simp [hc, rate]
      have hp : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
      unfold rate
      apply (div_le_iff₀ hp).mpr
      linarith
    exact (div_le_iff₀ (by linarith : 0 < rate (N-c))).mpr (by linarith)
  rcases (show N-c = 0 ∨ N-c = 1 by omega) with h | h <;> norm_num [ratio, h, rate]

private theorem ratio_pair {N a b : ℕ} (hab : a + b ≤ N) :
    ratio N a * ratio N b ≤ 1 := by
  unfold ratio
  rw [div_mul_div_comm]
  rcases (mul_nonneg (rate_nn (N-a)) (rate_nn (N-b))).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  apply (div_le_iff₀ h).mpr
  rw [one_mul, mul_comm (rate a)]
  exact mul_le_mul (rate_mono (by omega)) (rate_mono (by omega)) (rate_nn _) (rate_nn _)

private theorem lift_nn (N c : ℕ) : 0 ≤ liftWt N c := Real.sqrt_nonneg _

private theorem lift_sq (N c : ℕ) : liftWt N c ^ 2 = 2 * ratio N c :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (ratio_nn _ _))

private theorem lift_le (N c : ℕ) : liftWt N c ≤ 2 := by
  nlinarith only [lift_sq N c, ratio_le N c, sq_nonneg (liftWt N c - 2)]

private theorem lift_pair {N a b : ℕ} (h : a + b ≤ N) :
    liftWt N a * liftWt N b ≤ 2 := by
  have hh : (liftWt N a * liftWt N b) ^ 2 ≤ 4 := by
    rw [mul_pow, lift_sq, lift_sq]
    calc
      _ = 4 * (ratio N a * ratio N b) := by ring
      _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left (ratio_pair h) (by norm_num)
      _ = _ := by ring
  nlinarith only [hh, sq_nonneg (liftWt N a * liftWt N b - 2)]

set_option maxHeartbeats 550000 in
private theorem edge_ratio (N c : ℕ) :
    w0 N c * w2 N c = ratio N c * (w1 N c)^2 := by
  unfold w0 w1 w2 ratio rate
  rw [Nat.cast_choose_two ℝ c, Nat.cast_choose_two ℝ (N-c)]
  by_cases hc : c = 0
  · simp [hc]
  by_cases hd : 2 ≤ N-c
  · have h1 : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    have h2 : (2 : ℝ) ≤ ((N-c : ℕ) : ℝ) := by exact_mod_cast hd
    have h3 : ((N-c : ℕ) : ℝ) ≠ 0 := by linarith
    have h4 : ((N-c : ℕ) : ℝ) - 1 ≠ 0 := by linarith
    field_simp <;> ring
  rcases (show N-c = 0 ∨ N-c = 1 by omega) with h | h <;> simp [h]

/-! ## The local expansion at a vertex -/

private def hits (s : Finset ℕ) (x : Paint) (b : Bool) : ℕ :=
  ∑ i ∈ s, if x i = b then 1 else 0

private def factor (i j : ℕ) (a : ℝ) (x : Paint) : ℝ :=
  if x i = x j then a else 1

private theorem hits_total (s : Finset ℕ) (x : Paint) (b : Bool) :
    hits s x b + hits s x (!b) = s.card := by
  unfold hits
  rw [← sum_add_distrib, card_eq_sum_ones]
  apply sum_congr rfl
  intro i _
  cases b <;> cases hx : x i <;> simp

private theorem hits_same {x y : Paint} {s : Finset ℕ} (h : ∀ i ∈ s, x i = y i)
    (b : Bool) : hits s x b = hits s y b := by
  exact sum_congr rfl fun i hi => by rw [h i hi]

private theorem two_names {s : Finset ℕ} (hs : s.card = 2) {i j : ℕ}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) : s = {i,j} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset hi (singleton_subset_iff.mpr hj)
  · exact le_of_eq (hs.trans (card_pair_eq_two_iff.mpr hne).symm)

private theorem four_names {s : Finset ℕ} (hs : s.card = 4) {i j : ℕ}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    ∃ k l, s = {i,j,k,l} ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have hc : ((s.erase i).erase j).card = 2 := by
    rw [card_erase_of_mem hj', card_erase_of_mem hi, hs]
  obtain ⟨k,l,hkl,he⟩ := card_eq_two.mp hc
  have hk : k ∈ (s.erase i).erase j := by rw [he]; simp
  have hl : l ∈ (s.erase i).erase j := by rw [he]; simp
  simp only [mem_erase] at hk hl
  refine ⟨k,l,?_,hkl,hk.2.1.symm,hl.2.1.symm,hk.1.symm,hl.1.symm⟩
  rw [← he, insert_erase hj', insert_erase hi]

/-- The budget B is the capacity already removed from this vertex.
With four ends the weight is only required on balanced colorings. -/
private structure Fit (N B : ℕ) (s : Finset ℕ) (W : Paint → ℝ) : Prop where
  dep : ∀ x y : Paint, (∀ i ∈ s, x i = y i) → W x = W y
  small : s.card ≤ 3 → W = (fun _ => 1) ∨
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ c ≤ B, W = factor i j (liftWt N c)
  four : s.card = 4 → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 ∧ ∀ x, hits s x true = 2 → W x = factor i j a x

section Local

variable {N B : ℕ} {s : Finset ℕ} {W : Paint → ℝ}

private theorem Fit.empty (N B : ℕ) : Fit N B ∅ (fun _ => 1) := by
  exact ⟨fun _ _ _ => rfl, fun _ => Or.inl rfl, by simp⟩

private theorem Fit.single (h : Fit N B s W) (i : ℕ) (hi : i ∉ s) :
    Fit N (B+1) (insert i s) W := by
  refine ⟨fun x y e => h.dep x y (fun _ hk => e _ (mem_insert_of_mem hk)), ?_, ?_⟩
  · intro hc
    rw [card_insert_of_notMem hi] at hc
    rcases h.small (by omega) with one | ⟨a,ha,b,hb,ne,c,hc',eq⟩
    · exact Or.inl one
    · exact Or.inr ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,ne,c,by omega,eq⟩
  · intro hc
    rw [card_insert_of_notMem hi] at hc
    rcases h.small (by omega) with one | ⟨a,ha,b,hb,ne,c,_,eq⟩
    · obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < s.card by omega)
      refine ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,ne,1,by norm_num,
        by norm_num,fun x _ => ?_⟩
      simp [one, factor]
    · exact ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,ne,liftWt N c,
        lift_nn _ _,lift_le _ _,fun _ _ => congrFun eq _⟩

private theorem paired_colors (i j a b : ℕ) (hi : i ∉ ({a,b} : Finset ℕ))
    (hj : j ∉ ({a,b} : Finset ℕ)) (hne : i ≠ j) (hab : a ≠ b)
    (x : Paint) (hx : hits {i,j,a,b} x true = 2) : x a = x b ↔ x i = x j := by
  have fi : i ∉ insert j ({a,b} : Finset ℕ) := fun h => (mem_insert.mp h).elim hne hi
  unfold hits at hx
  rw [sum_insert fi, sum_insert hj, sum_insert (by simpa using hab : a ∉ ({b} : Finset ℕ)),
      sum_singleton] at hx
  cases hi' : x i <;> cases hj' : x j <;> cases ha : x a <;> cases hb : x b <;>
    simp [hi', hj', ha, hb] at hx ⊢

private theorem Fit.double (h : Fit N B s W) (c i j : ℕ) (hcap : B+c ≤ N)
    (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j) :
    Fit N (B+c) (insert i (insert j s))
      (fun x => factor i j (liftWt N c) x * W x) := by
  have hi' : i ∉ insert j s := by simp [hne, hi]
  have mi : i ∈ insert i (insert j s) := mem_insert_self _ _
  have mj : j ∈ insert i (insert j s) := mem_insert_of_mem (mem_insert_self _ _)
  refine ⟨?_,?_,?_⟩
  · intro x y e
    have d := h.dep x y fun k hk => e k (mem_insert_of_mem (mem_insert_of_mem hk))
    simp only [factor, e i mi, e j mj, d]
  · intro hs
    rw [card_insert_of_notMem hi', card_insert_of_notMem hj] at hs
    rcases h.small (by omega) with one | ⟨a,ha,b,hb,ne,_⟩
    · refine Or.inr ⟨i,mi,j,mj,hne,c,by omega,?_⟩
      funext x
      simp only [one, mul_one]
    · have hc : 1 < s.card := one_lt_card.mpr ⟨a,ha,b,hb,ne⟩
      omega
  · intro hs
    rw [card_insert_of_notMem hi', card_insert_of_notMem hj] at hs
    rcases h.small (by omega) with one | ⟨a,ha,b,hb,ne,k,hk,eq⟩
    · refine ⟨i,mi,j,mj,hne,liftWt N c,lift_nn _ _,lift_le _ _,fun x _ => ?_⟩
      simp only [one, mul_one]
    · refine ⟨i,mi,j,mj,hne,liftWt N c * liftWt N k,mul_nonneg (lift_nn _ _) (lift_nn _ _),
        lift_pair (by omega),fun x hx => ?_⟩
      have es := two_names (show s.card = 2 by omega) ha hb ne
      rw [es] at hi hj hx
      have same := paired_colors i j a b hi hj hne ne x hx
      rw [eq]
      simp only [factor, same]
      split_ifs <;> simp

private def gate (s : Finset ℕ) (d : ℕ) (x : Paint) : ℝ :=
  if d + hits s x true = 2 ∧ d + hits s x false = 2 then 1 else 0

private theorem two_gates (i j : ℕ) (hne : i ≠ j) (a : ℝ) :
    Wind {i,j} (fun x => factor i j a x * gate {i,j} 1 x) := by
  have e : (fun x => factor i j a x * gate {i,j} 1 x) = bar i j (fun _ => 1) := by
    funext x
    have hn : i ∉ ({j} : Finset ℕ) := by simp [hne]
    simp only [gate, hits, factor, bar, sum_insert hn, sum_singleton]
    cases hi : x i <;> cases hj : x j <;> norm_num
  rw [e]
  exact Wind.bond i j (by simp) (by simp) hne (Wind.weight _ _ zero_le_one)

private theorem two_bonds (i j k l : ℕ) (hi : i ∈ s) (hj : j ∈ s)
    (hk : k ∈ s) (hl : l ∈ s) (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (r : ℝ) (hr : 0 ≤ r) : Wind s (bar i j (bar k l (fun _ => r))) :=
  Wind.bond i j hi hj hij (Wind.bond k l
    (mem_erase.mpr ⟨hjk.symm,mem_erase.mpr ⟨hik.symm,hk⟩⟩)
    (mem_erase.mpr ⟨hjl.symm,mem_erase.mpr ⟨hil.symm,hl⟩⟩)
    hkl (Wind.weight _ r hr))

set_option maxHeartbeats 1200000 in
private theorem four_gates (i j k l : ℕ) (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 2) :
    Wind {i,j,k,l} (fun x => factor i j a x * gate {i,j,k,l} 0 x) := by
  have hi : i ∈ ({i,j,k,l} : Finset ℕ) := by simp
  have hj : j ∈ ({i,j,k,l} : Finset ℕ) := by simp
  have hk : k ∈ ({i,j,k,l} : Finset ℕ) := by simp
  have hl : l ∈ ({i,j,k,l} : Finset ℕ) := by simp
  have p := two_bonds i j k l hi hj hk hl hij hkl hik hil hjk hjl (1-a/2) (by linarith)
  have q := two_bonds i k j l hi hk hj hl hik hjl hij hil hjk.symm hkl (a/2) (by linarith)
  have r := two_bonds i l j k hi hl hj hk hil hjk hij hik hjl.symm hkl.symm (a/2) (by linarith)
  have e : (fun x => factor i j a x * gate {i,j,k,l} 0 x) =
      (fun x => bar i j (bar k l (fun _ => 1-a/2)) x +
        (bar i k (bar j l (fun _ => a/2)) x + bar i l (bar j k (fun _ => a/2)) x)) := by
    funext x
    have fi : i ∉ ({j,k,l} : Finset ℕ) := by simp [hij, hik, hil]
    have fj : j ∉ ({k,l} : Finset ℕ) := by simp [hjk, hjl]
    have fk : k ∉ ({l} : Finset ℕ) := by simp [hkl]
    simp only [factor, bar, gate, hits, sum_insert fi, sum_insert fj, sum_insert fk, sum_singleton]
    cases hi' : x i <;> cases hj' : x j <;> cases hk' : x k <;> cases hl' : x l <;>
      norm_num <;> ring
  rw [e]
  exact Wind.plus p (Wind.plus q r)

private theorem Fit.expand (h : Fit N B s W) (d : ℕ) :
    Wind s (fun x => W x * gate s d x) := by
  by_cases hs : d + d + s.card = 4
  · have cases' : (s.card = 0 ∧ d = 2) ∨ (s.card = 2 ∧ d = 1) ∨
        (s.card = 4 ∧ d = 0) := by omega
    rcases cases' with ⟨hc,rfl⟩ | ⟨hc,rfl⟩ | ⟨hc,rfl⟩
    · have e := card_eq_zero.mp hc
      subst s
      have eq : (fun x => W x * gate ∅ 2 x) = (fun _ => 1) := by
        rcases h.small (by simp) with h | ⟨i,hi,_⟩
        · simp [h, gate, hits]
        · simp at hi
      rw [eq]
      exact Wind.weight _ _ zero_le_one
    · rcases h.small (by omega) with one | ⟨i,hi,j,hj,hne,c,_,hw⟩
      · obtain ⟨i,j,hne,e⟩ := card_eq_two.mp hc
        rw [e, one]
        simpa only [factor, ite_self] using two_gates i j hne 1
      · rw [two_names hc hi hj hne, hw]
        exact two_gates i j hne _
    · obtain ⟨i,hi,j,hj,hne,a,ha,hb,hw⟩ := h.four hc
      obtain ⟨k,l,e,hkl,hik,hil,hjk,hjl⟩ := four_names hc hi hj hne
      have eq : (fun x => W x * gate s 0 x) = (fun x => factor i j a x * gate s 0 x) := by
        funext x
        by_cases hx : hits s x true = 2
        · rw [hw x hx]
        · simp [gate, hx]
      rw [eq, e]
      exact four_gates _ _ _ _ hne hkl hik hil hjk hjl a ha hb
  · have eq : (fun x => W x * gate s d x) = (fun _ => 0) := by
      funext x
      have ht : hits s x true + hits s x false = s.card := hits_total s x true
      have bad : ¬(d + hits s x true = 2 ∧ d + hits s x false = 2) := by omega
      simp only [gate, if_neg bad, mul_zero]
    rw [eq]
    exact Wind.weight _ _ le_rfl

end Local

/-! ## A boundary with exposed ends

The state d counts selections already made. In particular exceeding
the demand of two gives zero without any truncated subtraction. -/

private abbrev Mass (V : Type) := (V → ℕ) → ℝ

private def pile {V : Type} [DecidableEq V] (v : V) (c : ℕ) : V → ℕ :=
  fun w => if w = v then c else 0

private abbrev pt {V : Type} [DecidableEq V] (v : V) : V → ℕ := pile v 1

private def finish {V : Type} (d : V → ℕ) : ℝ :=
  if ∀ v, d v = 2 then 1 else 0

-- Evaluate before introducing a finite vertex type, so that both
-- evaluations use the same decision procedure as the definition.
private theorem finish_yes {V : Type} (d : V → ℕ) (h : ∀ v, d v = 2) :
    finish d = 1 := by
  unfold finish
  exact if_pos h

private theorem finish_no {V : Type} (d : V → ℕ) (h : ¬ ∀ v, d v = 2) :
    finish d = 0 := by
  unfold finish
  exact if_neg h

private structure Board (V : Type) where
  ends : V → Finset ℕ
  wt : V → Paint → ℝ

section Boundary

variable {V : Type} [Fintype V] [DecidableEq V]

private def Board.names (P : Board V) := univ.biUnion P.ends

private def Board.apart (P : Board V) : Prop :=
  ∀ v w, v ≠ w → Disjoint (P.ends v) (P.ends w)

private def Board.OK (P : Board V) (N : ℕ) (B : V → ℕ) : Prop :=
  P.apart ∧ ∀ v, Fit N (B v) (P.ends v) (P.wt v)

private def Board.pin (P : Board V) (v : V) (i : ℕ) : Board V :=
  ⟨fun w => if w = v then insert i (P.ends w) else P.ends w, P.wt⟩

private def Board.twins (P : Board V) (v : V) (i j : ℕ) (a : ℝ) : Board V :=
  ⟨((P.pin v j).pin v i).ends,
    fun w x => (if w = v then factor i j a x else 1) * P.wt w x⟩

private def Board.used (P : Board V) (σ : V → Bool) (x : Paint) : V → ℕ :=
  fun v => hits (P.ends v) x (σ v)

private def pic (σ : V → Bool) (P : Board V) (Z : Mass V) (d e : V → ℕ)
    (x : Paint) : ℝ :=
  (∏ v, P.wt v x) * (Z (d + P.used σ x) * Z (e + P.used (fun v => !(σ v)) x))

private theorem fresh_name (s : Finset ℕ) : ∃ i : ℕ, i ∉ s := by
  obtain ⟨n,hn⟩ := exists_nat_subset_range s
  exact ⟨n, fun h => (lt_irrefl n) (mem_range.mp (hn h))⟩

variable {P : Board V} {N : ℕ} {B : V → ℕ}

private theorem Board.in_names (P : Board V) (v : V) {i : ℕ} (hi : i ∈ P.ends v) :
    i ∈ P.names := mem_biUnion.mpr ⟨v,mem_univ _,hi⟩

private theorem Board.names_pin (P : Board V) (v : V) (i : ℕ) :
    (P.pin v i).names = insert i P.names := by
  ext k
  constructor
  · intro hk
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hk
    by_cases h : w = v
    · have hw' : k ∈ insert i (P.ends w) := by simpa only [Board.pin, if_pos h] using hw
      exact (mem_insert.mp hw').elim (fun e => mem_insert.mpr (Or.inl e))
        (fun he => mem_insert_of_mem (P.in_names w he))
    · have hw' : k ∈ P.ends w := by simpa only [Board.pin, if_neg h] using hw
      exact mem_insert_of_mem (P.in_names w hw')
  · intro hk
    rcases mem_insert.mp hk with he | hk
    · subst k
      exact (P.pin v i).in_names v (by simp [Board.pin])
    · obtain ⟨w,_,hw⟩ := mem_biUnion.mp hk
      refine (P.pin v i).in_names w ?_
      by_cases h : w = v
      · simpa only [Board.pin, if_pos h] using (mem_insert_of_mem (b := i) hw)
      · simpa only [Board.pin, if_neg h] using hw

private theorem Board.names_twins (P : Board V) (v : V) (i j : ℕ) (a : ℝ) :
    (P.twins v i j a).names = insert i (insert j P.names) := by
  change ((P.pin v j).pin v i).names = _
  rw [Board.names_pin, Board.names_pin]

private theorem Board.apart_pin (h : P.apart) (v : V) (i : ℕ) (hi : i ∉ P.names) :
    (P.pin v i).apart := by
  intro a b hab
  apply disjoint_left.mpr
  intro k hka hkb
  have ex (w : V) (hw : k ∈ (P.pin v i).ends w) :
      (w = v ∧ k = i) ∨ k ∈ P.ends w := by
    by_cases hv : w = v
    · have hh : k ∈ insert i (P.ends w) := by simpa only [Board.pin, if_pos hv] using hw
      exact (mem_insert.mp hh).imp_left (fun e => ⟨hv,e⟩)
    · exact Or.inr (by simpa only [Board.pin, if_neg hv] using hw)
  rcases ex a hka with ⟨ha,ea⟩ | ha <;> rcases ex b hkb with ⟨hb,eb⟩ | hb
  · exact hab (ha.trans hb.symm)
  · exact hi (ea ▸ P.in_names b hb)
  · exact hi (eb ▸ P.in_names a ha)
  · exact disjoint_left.mp (h a b hab) ha hb

private theorem Board.OK.pin (h : P.OK N B) (v : V) (i : ℕ) (hi : i ∉ P.names) :
    (P.pin v i).OK N (B + pt v) := by
  refine ⟨Board.apart_pin h.1 v i hi, fun w => ?_⟩
  by_cases hw : w = v
  · subst w
    have hv : i ∉ P.ends v := fun he => hi (P.in_names v he)
    simpa [Board.pin, pt, pile] using (h.2 v).single i hv
  · simpa [Board.pin, pt, pile, hw] using h.2 w

private theorem Board.OK.twins (h : P.OK N B) (v : V) (i j c : ℕ)
    (hi : i ∉ P.names) (hj : j ∉ P.names) (hne : i ≠ j) (hc : B v + c ≤ N) :
    (P.twins v i j (liftWt N c)).OK N (B + pile v c) := by
  have hi' : i ∉ (P.pin v j).names := by rw [Board.names_pin]; simp [hi, hne]
  refine ⟨Board.apart_pin (Board.apart_pin h.1 v j hj) v i hi', fun w => ?_⟩
  by_cases hw : w = v
  · subst w
    have hv : i ∉ P.ends v := fun he => hi (P.in_names v he)
    have hv' : j ∉ P.ends v := fun he => hj (P.in_names v he)
    simpa [Board.twins, Board.pin, pile] using (h.2 v).double c i j hc hv hv' hne
  · simpa [Board.twins, Board.pin, pile, hw] using h.2 w

private theorem Board.OK.same (h : P.OK N B) (σ : V → Bool) (Z : Mass V) (d e : V → ℕ)
    {x y : Paint} (he : ∀ i ∈ P.names, x i = y i) :
    pic σ P Z d e x = pic σ P Z d e y := by
  have hh (v : V) (i) (hi : i ∈ P.ends v) : x i = y i := he i (P.in_names v hi)
  have hu (τ : V → Bool) : P.used τ x = P.used τ y := funext fun v => hits_same (hh v) _
  have hw : (∏ v, P.wt v x) = ∏ v, P.wt v y := prod_congr rfl fun v _ =>
    (h.2 v).dep x y (hh v)
  unfold pic
  rw [hw, hu, hu]

private theorem Board.used_pin (P : Board V) (σ : V → Bool) (v : V) (i : ℕ)
    (hi : i ∉ P.names) (x : Paint) :
    (P.pin v i).used σ x = P.used σ x + if x i = σ v then pt v else 0 := by
  funext w
  by_cases hw : w = v
  · subst w
    have hn : i ∉ P.ends v := fun e => hi (P.in_names v e)
    by_cases he : x i = σ v <;>
      simp [Board.used, Board.pin, hits, sum_insert hn, he, pt, pile, add_comm]
  · by_cases he : x i = σ v <;> simp [Board.used, Board.pin, hw, he, pt, pile]

private theorem pic_pin (P : Board V) (σ : V → Bool) (v : V) (i : ℕ)
    (hi : i ∉ P.names) (Z : Mass V) (d e : V → ℕ) (x : Paint) :
    pic σ (P.pin v i) Z d e x =
      if x i = σ v then pic σ P Z (d + pt v) e x else pic σ P Z d (e + pt v) x := by
  have wt : (P.pin v i).wt = P.wt := rfl
  simp only [pic, Board.used_pin P σ v i hi, Board.used_pin P (fun t => !(σ t)) v i hi, wt]
  by_cases h : x i = σ v
  · have hn : x i ≠ !(σ v) := by rw [h]; cases σ v <;> decide
    simp only [if_pos h, if_neg hn, add_zero]
    rw [add_right_comm d (pt v), add_assoc d]
  · have he : x i = !(σ v) := by
      cases hi' : x i <;> cases hv : σ v <;> simp [hi', hv] at h ⊢
    simp only [if_neg h, if_pos he, add_zero]
    rw [add_right_comm e (pt v), add_assoc e]

private theorem pic_twins (P : Board V) (σ : V → Bool) (v : V) (i j : ℕ)
    (a : ℝ) (Z : Mass V) (d e : V → ℕ) (x : Paint) :
    pic σ (P.twins v i j a) Z d e x =
      factor i j a x * pic σ ((P.pin v j).pin v i) Z d e x := by
  have hw : (∏ w, (P.twins v i j a).wt w x) = factor i j a x * ∏ w, P.wt w x := by
    have hsplit (w : V) : (P.twins v i j a).wt w x =
        (if w = v then factor i j a x else 1) * P.wt w x := by
      by_cases h : w = v <;> simp [Board.twins, h]
    simp_rw [hsplit, prod_mul_distrib]
    simp
  unfold pic
  rw [hw, mul_assoc] <;> rfl

private theorem finish_prod (d : V → ℕ) :
    finish d = ∏ v, if d v = 2 then (1 : ℝ) else 0 := by
  by_cases h : ∀ v, d v = 2
  · rw [finish_yes d h]
    symm
    exact prod_eq_one fun v _ => if_pos (h v)
  · rw [finish_no d h]
    obtain ⟨v,hv⟩ := not_forall.mp h
    symm
    apply prod_eq_zero (mem_univ v)
    exact if_neg hv

set_option maxHeartbeats 620000 in
private theorem Board.OK.base (h : P.OK N B) (σ : V → Bool) (d : V → ℕ) :
    Wind P.names (pic σ P finish d d) := by
  let F (v : V) (x : Paint) := P.wt v x * gate (P.ends v) (d v) x
  have pw (U : Finset V) : Wind (U.biUnion P.ends) (fun x => ∏ v ∈ U, F v x) := by
    induction U using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      exact Wind.weight _ _ zero_le_one
    | insert v U hv ih =>
      have hd : Disjoint (P.ends v) (U.biUnion P.ends) := by
        apply disjoint_left.mpr
        intro i hi hu
        obtain ⟨w,hw,hw'⟩ := mem_biUnion.mp hu
        have ne : v ≠ w := by rintro rfl; contradiction
        exact disjoint_left.mp (h.1 v w ne) hi hw'
      simp only [biUnion_insert, prod_insert hv]
      exact ((h.2 v).expand (d v)).times ih hd
  have eq : pic σ P finish d d = fun x => ∏ v, F v x := by
    funext x
    unfold pic
    rw [finish_prod, finish_prod, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro v _
    simp only [F, Board.used, Pi.add_apply, gate]
    by_cases h₀ : d v + hits (P.ends v) x false = 2 <;>
      by_cases h₁ : d v + hits (P.ends v) x true = 2 <;>
      rcases Bool.eq_false_or_eq_true (σ v) with hs | hs <;> simp [hs, h₀, h₁]
  rw [eq]
  exact pw univ

end Boundary

/-! ## Network operations -/

private def shift {V : Type} (p : V → ℕ) (a b c : ℝ) (Z : Mass V) : Mass V :=
  fun d => a * Z d + b * Z (d+p) + c * Z (d+p+p)

private def leaf {V : Type} [DecidableEq V] (v : V) (a : ℝ) (Z : Mass V) : Mass V :=
  shift (pt v) 1 a 0 Z

private def link {V : Type} [DecidableEq V] (N : ℕ) (v w : V) (c : ℕ) (Z : Mass V) :
    Mass V := shift (pt v + pt w) (w0 N c) (w1 N c) (w2 N c) Z

private inductive Net {V : Type} [DecidableEq V] (N : ℕ) (σ : V → Bool) :
    ℕ → (V → ℕ) → Mass V → Prop
  | start : Net N σ 0 0 finish
  | free {l : ℕ} {C : V → ℕ} {Z : Mass V} (v : V) (a : ℝ) (ha : 0 ≤ a) (h : Net N σ l C Z) :
      Net N σ (l+1) (C + pt v) (leaf v a Z)
  | edge {l : ℕ} {C : V → ℕ} {Z : Mass V} (v w : V) (c : ℕ) (hne : σ v ≠ σ w) (hc : 0 < c) (h : Net N σ l C Z) :
      Net N σ (l+1) (C + pile v c + pile w c) (link N v w c Z)

section Switch

variable {V : Type} [Fintype V] [DecidableEq V]
  {N : ℕ} {σ : V → Bool} {C B : V → ℕ} {P : Board V} {Z : Mass V}

private def Pairable (N : ℕ) (σ : V → Bool) (C : V → ℕ) (Z : Mass V) : Prop :=
  ∀ (P : Board V) (B : V → ℕ), P.OK N B → (∀ v, B v + C v ≤ N) →
    ∀ d : V → ℕ, Wind P.names (pic σ P Z d d)

private def mixed (σ : V → Bool) (P : Board V) (Z : Mass V) (d p : V → ℕ) : Paint → ℝ :=
  fun x => pic σ P Z (d+p) d x + pic σ P Z d (d+p) x

private def middle (σ : V → Bool) (P : Board V) (Z : Mass V) (d p : V → ℕ)
    (a : ℝ) : Paint → ℝ :=
  fun x => a^2 * mixed σ P Z d (p+p) x + 2 * pic σ P Z (d+p) (d+p) x

private theorem pin_drop (h : P.OK N B) (σ : V → Bool) (v : V) (i : ℕ)
    (hi : i ∉ P.names) (Z : Mass V) (d : V → ℕ) :
    dropEnd i (pic σ (P.pin v i) Z d d) = mixed σ P Z d (pt v) := by
  funext x
  have eq (c) (d e : V → ℕ) : pic σ P Z d e (put x i c) = pic σ P Z d e x :=
    h.same _ _ _ _ fun k hk => if_neg (show k ≠ i by rintro rfl; contradiction)
  simp only [dropEnd, pic_pin _ _ _ _ hi, eq, mixed]
  cases hv : σ v <;> simp [put, add_comm]

private theorem pins (P : Board V) (σ : V → Bool) (v w : V) (i j : ℕ)
    (hi : i ∉ P.names) (hj : j ∉ P.names) (hij : i ≠ j) (hs : σ v ≠ σ w)
    (Z : Mass V) (d e : V → ℕ) (x : Paint) (hx : x i ≠ x j) :
    pic σ ((P.pin v i).pin w j) Z d e x =
      if x i = σ v then pic σ P Z (d+(pt v + pt w)) e x
      else pic σ P Z d (e+(pt v + pt w)) x := by
  have hj' : j ∉ (P.pin v i).names := by rw [Board.names_pin]; simp [hij.symm, hj]
  have corr : x j = σ w ↔ x i = σ v := by
    cases h1 : x i <;> cases h2 : x j <;> cases h3 : σ v <;> cases h4 : σ w <;>
      simp [h1,h2,h3,h4] at hs hx ⊢
  simp only [pic_pin _ _ _ _ hj', pic_pin _ _ _ _ hi, corr]
  split_ifs <;> simp only [add_assoc, add_comm, add_left_comm]

private theorem pins_glue (h : P.OK N B) (v w : V) (i j : ℕ)
    (hi : i ∉ P.names) (hj : j ∉ P.names) (hij : i ≠ j) (hs : σ v ≠ σ w)
    (Z : Mass V) (d : V → ℕ) :
    seam i j (pic σ ((P.pin v i).pin w j) Z d d) = mixed σ P Z d (pt v + pt w) := by
  funext x
  have eq (c b) (d e : V → ℕ) :
      pic σ P Z d e (put (put x i c) j b) = pic σ P Z d e x := by
    refine h.same _ _ _ _ fun k hk => ?_
    have ki : k ≠ i := by rintro rfl; contradiction
    have kj : k ≠ j := by rintro rfl; contradiction
    simp [put,ki,kj]
  have hx (a b : Bool) (ne : a ≠ b) :
      put (put x i a) j b i ≠ put (put x i a) j b j := by simp [put,hij,ne]
  unfold seam mixed
  rw [pins P σ v w i j hi hj hij hs Z d d (put (put x i false) j true)
        (hx false true (by decide)),
      pins P σ v w i j hi hj hij hs Z d d (put (put x i true) j false)
        (hx true false (by decide))]
  simp only [eq]
  cases hv : σ v <;> simp [put,hij,add_comm]

private theorem flip_eq {a b c d : Bool} (h : a ≠ b) (k : c ≠ d) :
    b = d ↔ a = c := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp at h k ⊢

private def twinsTerm (σ : V → Bool) (P : Board V) (Z : Mass V) (d p : V → ℕ)
    (a : ℝ) (b c r : Bool) (x : Paint) : ℝ :=
  if b = c then a^2 * (if b = r then pic σ P Z (d+(p+p)) d x
    else pic σ P Z d (d+(p+p)) x)
  else pic σ P Z (d+p) (d+p) x

set_option maxHeartbeats 1400000 in
private theorem twins_eval (h : P.OK N B) (v w : V) (i j k l : ℕ)
    (hi : i ∉ P.names) (hj : j ∉ P.names) (hk : k ∉ P.names) (hl : l ∉ P.names)
    (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hs : σ v ≠ σ w)
    (Z : Mass V) (d : V → ℕ) (a : ℝ) (x : Paint) (b c : Bool) :
    pic σ ((P.twins v i k a).twins w j l a) Z d d
        (put (put (put (put x i b) j (!b)) k c) l (!c)) =
      twinsTerm σ P Z d (pt v + pt w) a b c (σ v) x := by
  let y := put (put (put (put x i b) j (!b)) k c) l (!c)
  have hyi : y i = b := by simp [y,put,hij,hik,hil]
  have hyj : y j = !b := by simp [y,put,hjk,hjl]
  have hyk : y k = c := by simp [y,put,hkl]
  have hyl : y l = !c := by simp [y,put]
  have ed (s t : V → ℕ) : pic σ P Z s t y = pic σ P Z s t x := by
    refine h.same _ _ _ _ fun m hm => ?_
    have mi : m ≠ i := by rintro rfl; contradiction
    have mj : m ≠ j := by rintro rfl; contradiction
    have mk : m ≠ k := by rintro rfl; contradiction
    have ml : m ≠ l := by rintro rfl; contradiction
    simp [y,put,mi,mj,mk,ml]
  have h₁ : i ∉ (P.pin v k).names := by simp [Board.names_pin,hik,hi]
  have h₂ : l ∉ (P.twins v i k a).names := by
    simp [Board.names_twins,hil.symm,hkl.symm,hl]
  have h₃ : j ∉ ((P.twins v i k a).pin w l).names := by
    simp [Board.names_pin,Board.names_twins,hjl,hij.symm,hjk,hj]
  have nb : b ≠ !b := by cases b <;> decide
  have nc : c ≠ !c := by cases c <;> decide
  change pic σ _ Z d d y = _
  simp only [pic_twins, pic_pin _ _ _ _ h₃, pic_pin _ _ _ _ h₂, pic_pin _ _ _ _ h₁,
    pic_pin _ _ _ _ hk, ed, factor, hyi, hyj, hyk, hyl, twinsTerm, flip_eq nb hs,
    flip_eq nc hs, flip_eq nb nc]
  by_cases hb : b = σ v <;> by_cases hc : c = σ v
  · have eq := hb.trans hc.symm
    simp only [if_pos hb, if_pos hc, if_pos eq, pow_two, mul_assoc, add_assoc,
      add_comm, add_left_comm]
  · have ne : b ≠ c := fun he => hc (he.symm.trans hb)
    simp only [if_pos hb, if_neg hc, if_neg ne, one_mul, add_assoc, add_comm, add_left_comm]
  · have ne : b ≠ c := fun he => hb (he.trans hc)
    simp only [if_neg hb, if_pos hc, if_neg ne, one_mul, add_assoc, add_comm, add_left_comm]
  · have eq : b = c := by cases b <;> cases c <;> cases hv : σ v <;> simp [hv] at hb hc ⊢
    simp only [if_neg hb, if_neg hc, if_pos eq, pow_two, mul_assoc, add_assoc,
      add_comm, add_left_comm]

private theorem twins_glue (h : P.OK N B) (v w : V) (i j k l : ℕ)
    (hi : i ∉ P.names) (hj : j ∉ P.names) (hk : k ∉ P.names) (hl : l ∉ P.names)
    (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hs : σ v ≠ σ w)
    (Z : Mass V) (d : V → ℕ) (a : ℝ) :
    seam i j (seam k l (pic σ ((P.twins v i k a).twins w j l a) Z d d)) =
      middle σ P Z d (pt v + pt w) a := by
  funext x
  have e := twins_eval h v w i j k l hi hj hk hl hij hkl hik hil hjk hjl hs Z d a x
  have e00 := e false false
  have e01 := e false true
  have e10 := e true false
  have e11 := e true true
  simp only [Bool.not_false, Bool.not_true] at e00 e01 e10 e11
  simp only [seam]
  rw [e00, e01, e10, e11]
  cases hv : σ v <;> simp [twinsTerm, middle, mixed] <;> ring

private theorem Pairable.free_mixed (z : Pairable N σ C Z) (h : P.OK N B)
    (v : V) (hc : ∀ u, B u + (C + pt v) u ≤ N) (d : V → ℕ) :
    Wind P.names (mixed σ P Z d (pt v)) := by
  obtain ⟨i,hi⟩ := fresh_name P.names
  have hcap (u : V) : (B + pt v) u + C u ≤ N := by
    have := hc u
    simp only [Pi.add_apply] at this ⊢
    omega
  have m := (z _ _ (h.pin v i hi) hcap d).drop i
  rw [pin_drop h _ _ _ hi, Board.names_pin, erase_insert hi] at m
  exact m

private theorem Pairable.edge_mixed (z : Pairable N σ C Z) (h : P.OK N B)
    (v w : V) (hs : σ v ≠ σ w) (hc : ∀ u, B u + (C + pt v + pt w) u ≤ N)
    (d : V → ℕ) : Wind P.names (mixed σ P Z d (pt v + pt w)) := by
  obtain ⟨i,hi⟩ := fresh_name P.names
  obtain ⟨j,hj'⟩ := fresh_name (insert i P.names)
  have hj : j ∉ P.names := fun h => hj' (mem_insert_of_mem h)
  have hij : i ≠ j := by rintro rfl; exact hj' (mem_insert_self _ _)
  have hcap (u : V) : (B + pt v + pt w) u + C u ≤ N := by
    have := hc u
    simp only [Pi.add_apply] at this ⊢
    omega
  have hok := (h.pin v i hi).pin w j (by rwa [Board.names_pin])
  have m := (z _ _ hok hcap d).glue i j hij
  rw [pins_glue h v w i j hi hj hij hs, Board.names_pin, Board.names_pin] at m
  apply m.enlarge
  intro k hk
  simp only [mem_erase, mem_insert] at hk
  tauto

set_option maxHeartbeats 670000 in
private theorem Pairable.edge_middle (z : Pairable N σ C Z) (h : P.OK N B)
    (v w : V) (c : ℕ) (hs : σ v ≠ σ w)
    (hc : ∀ u, B u + (C + pile v c + pile w c) u ≤ N) (d : V → ℕ) :
    Wind P.names (middle σ P Z d (pt v + pt w) (liftWt N c)) := by
  obtain ⟨i,hi⟩ := fresh_name P.names
  obtain ⟨j,hj'⟩ := fresh_name (insert i P.names)
  obtain ⟨k,hk'⟩ := fresh_name (insert j (insert i P.names))
  obtain ⟨l,hl'⟩ := fresh_name (insert k (insert j (insert i P.names)))
  simp only [mem_insert, not_or] at hj' hk' hl'
  obtain ⟨(ji : j ≠ i),hj⟩ := hj'
  obtain ⟨(kj : k ≠ j),(ki : k ≠ i),hk⟩ := hk'
  obtain ⟨(lk : l ≠ k),(lj : l ≠ j),(li : l ≠ i),hl⟩ := hl'
  have hcap (u : V) : (B + pile v c + pile w c) u + C u ≤ N := by
    have := hc u
    simp only [Pi.add_apply] at this ⊢
    omega
  have hv : B v + c ≤ N := by
    have := hcap v
    have ev : pile v c v = c := by simp [pile]
    simp only [Pi.add_apply, ev] at this
    omega
  have hw : (B + pile v c) w + c ≤ N := by
    have := hcap w
    have ew : pile w c w = c := by simp [pile]
    simp only [Pi.add_apply, ew] at this ⊢
    omega
  have ha := h.twins v i k c hi hk ki.symm hv
  have hb := ha.twins w j l c
    (by simp [Board.names_twins,ji,kj.symm,hj]) (by simp [Board.names_twins,li,lk,hl])
    lj.symm hw
  have m := ((z _ _ hb hcap d).glue k l lk.symm).glue i j ji.symm
  rw [twins_glue h v w i j k l hi hj hk hl ji.symm lk.symm ki.symm li.symm kj.symm
    lj.symm hs, Board.names_twins, Board.names_twins] at m
  apply m.enlarge
  intro t ht
  simp only [mem_erase, mem_insert] at ht
  tauto

private theorem leaf_square (σ : V → Bool) (P : Board V) (Z : Mass V)
    (v : V) (a : ℝ) (d : V → ℕ) :
    pic σ P (leaf v a Z) d d = fun x => pic σ P Z d d x +
      a * mixed σ P Z d (pt v) x + a^2 * pic σ P Z (d+pt v) (d+pt v) x := by
  funext x
  simp only [leaf, shift, mixed, pic, zero_mul, add_zero, add_assoc, add_left_comm, add_comm]
  ring

set_option maxHeartbeats 1200000 in
private theorem shift_square (σ : V → Bool) (P : Board V) (Z : Mass V)
    (p : V → ℕ) (a b c r : ℝ) (h : a*c = r^2/2 * b^2) (d : V → ℕ) :
    pic σ P (shift p a b c Z) d d = fun x =>
      a^2 * pic σ P Z d d x + (a*b) * mixed σ P Z d p x +
      (b^2/2) * middle σ P Z d p r x + (b*c) * mixed σ P Z (d+p) p x +
      c^2 * pic σ P Z (d+p+p) (d+p+p) x := by
  funext x
  calc
    _ = a^2 * pic σ P Z d d x + (a*b) * mixed σ P Z d p x +
        (a*c) * mixed σ P Z d (p+p) x + b^2 * pic σ P Z (d+p) (d+p) x +
        (b*c) * mixed σ P Z (d+p) p x + c^2 * pic σ P Z (d+p+p) (d+p+p) x := by
      simp only [shift, mixed, pic, add_assoc, add_left_comm, add_comm]
      ring
    _ = _ := by rw [h]; unfold middle; ring

set_option maxHeartbeats 800000 in
private theorem Net.pairable {l : ℕ} (h : Net N σ l C Z) : Pairable N σ C Z := by
  induction h with
  | start => exact fun P _ hp _ d => hp.base σ d
  | @free l C Z v a ha _ ih =>
    intro P B hp hc d
    have h' (u : V) : B u + C u ≤ N := by
      have := hc u
      simp only [Pi.add_apply] at this
      omega
    have z := ih P B hp h'
    rw [leaf_square]
    exact Wind.plus (Wind.plus (z d) ((Pairable.free_mixed ih hp v hc d).scale a ha))
      ((z (d+pt v)).scale (a^2) (sq_nonneg a))
  | @edge l C Z v w c hs hc _ ih =>
    intro P B hp bound d
    have h' (u : V) : B u + C u ≤ N := by
      have := bound u
      simp only [Pi.add_apply] at this
      omega
    have h'' (u : V) : B u + (C + pt v + pt w) u ≤ N := by
      have le (t : V) : pt t u ≤ pile t c u := by
        by_cases h : u = t
        · simp [pt,pile,h] <;> omega
        · simp [pt,pile,h]
      have h1 := le v
      have h2 := le w
      have := bound u
      simp only [Pi.add_apply] at this ⊢
      omega
    have eq : w0 N c * w2 N c = (liftWt N c)^2 / 2 * (w1 N c)^2 := by
      rw [edge_ratio, lift_sq]
      ring
    have z := ih P B hp h'
    have m := Pairable.edge_mixed ih hp v w hs h''
    have t := Pairable.edge_middle ih hp v w c hs bound d
    unfold link
    rw [shift_square σ P Z _ _ _ _ _ eq]
    have a := (z d).scale ((w0 N c)^2) (sq_nonneg _)
    have b := (m d).scale _ (mul_nonneg (w0_nn N c) (w1_nn N c))
    have g := t.scale ((w1 N c)^2/2) (by positivity)
    have k := (m (d+(pt v + pt w))).scale _ (mul_nonneg (w1_nn N c) (w2_nn N c))
    exact Wind.plus (Wind.plus (Wind.plus (Wind.plus a b) g) k)
      ((z (d+(pt v+pt w)+(pt v+pt w))).scale ((w2 N c)^2) (sq_nonneg _))

set_option maxHeartbeats 700000 in
/-- Exposing a single end on each side. In the unfavorable product
their colors coincide after the reversal on the second side. -/
private theorem Net.sign {l : ℕ} (h : Net N σ l C Z) (hc : ∀ u, C u ≤ N)
    (v w : V) (hs : σ v ≠ σ w) (hv : C v < N) (hw : C w < N) (d : V → ℕ) :
    Z (d+pt v) * Z (d+pt w) ≤ Z d * Z (d+pt v+pt w) := by
  let P : Board V := ⟨fun _ => ∅,fun _ _ => 1⟩
  have hP : P.OK N 0 := ⟨fun _ _ _ => by simp [P],fun _ => Fit.empty _ _⟩
  have he : P.names = ∅ := by ext i; simp [P,Board.names]
  have h0 : 0 ∉ P.names := by simp [he]
  have h1 : 1 ∉ (P.pin v 0).names := by simp [Board.names_pin, he]
  have hQ := (hP.pin v 0 h0).pin w 1 h1
  have ne : v ≠ w := fun e => hs (congrArg σ e)
  have hb (u : V) : ((0 : V → ℕ) + pt v + pt w) u + C u ≤ N := by
    by_cases a : u = v
    · subst u
      simp [pt, pile, ne] <;> omega
    by_cases b : u = w
    · subst u
      simp [pt, pile, ne.symm] <;> omega
    simpa [pt, pile, a, b] using hc u
  have z := h.pairable _ _ hQ hb d
  let x : Paint := fun _ => σ v
  let y : Paint := fun i => if i = 0 then σ v else σ w
  have sub : ((P.pin v 0).pin w 1).names ⊆ {0,1} := by
    intro i hi
    simp only [Board.names_pin, he, mem_insert, mem_singleton, notMem_empty] at hi ⊢
    tauto
  have hxy := z.compare 0 1 sub x y rfl
  have base (d e : V → ℕ) (u : Paint) : pic σ P Z d e u = Z d * Z e := by
    have empty (τ : V → Bool) : P.used τ u = 0 := by
      funext a
      simp [P, Board.used, hits]
    unfold pic
    rw [empty, empty]
    simp [P]
  simp only [pic_pin _ _ _ _ h1, pic_pin _ _ _ _ h0, base] at hxy
  simpa [x,y,hs,add_assoc,add_left_comm,add_comm,mul_comm] using hxy

end Switch

/-! ## Deleting a group at a terminal -/

section Deletion

variable {V : Type} [DecidableEq V] {N l : ℕ} {σ : V → Bool}
    {C : V → ℕ} {Z : Mass V}

set_option maxHeartbeats 660000 in
private theorem shift_comm (p q : V → ℕ) (a b c r s t : ℝ) (Z : Mass V) :
    shift p a b c (shift q r s t Z) = shift q r s t (shift p a b c Z) := by
  funext d
  simp only [shift, add_assoc, add_comm, add_left_comm]
  ring

private theorem link_rev (N : ℕ) (v w : V) (c : ℕ) (Z : Mass V) :
    link N v w c Z = link N w v c Z := by
  unfold link
  rw [add_comm (pt v)]

private theorem leaf_apply (v : V) (a : ℝ) (Z : Mass V) (d : V → ℕ) :
    leaf v a Z d = Z d + a * Z (d+pt v) := by simp [leaf, shift]

private theorem Net.pos (h : Net N σ l C Z) (d : V → ℕ) : 0 ≤ Z d := by
  induction h generalizing d with
  | start =>
    unfold finish
    split <;> norm_num
  | free v a ha _ ih =>
    rw [leaf_apply]
    exact add_nonneg (ih d) (mul_nonneg ha (ih _))
  | edge v w c _ _ _ ih =>
    unfold link shift
    exact add_nonneg (add_nonneg (mul_nonneg (w0_nn _ _) (ih d))
      (mul_nonneg (w1_nn _ _) (ih _))) (mul_nonneg (w2_nn _ _) (ih _))

private theorem Net.high (h : Net N σ l C Z) (d : V → ℕ) (v : V) (hv : 2 < d v) :
    Z d = 0 := by
  induction h generalizing d with
  | start =>
    exact finish_no d fun he => hv.ne (he v).symm
  | free w a _ _ ih =>
    rw [leaf_apply, ih d hv, ih (d+pt w) (by simp only [Pi.add_apply]; omega)]
    simp
  | edge u w c _ _ _ ih =>
    unfold link shift
    rw [ih d hv, ih (d + (pt u + pt w)) (by simp only [Pi.add_apply]; omega),
      ih (d + (pt u + pt w) + (pt u + pt w)) (by simp only [Pi.add_apply]; omega)]
    simp

private theorem Net.low (h : Net N σ l C Z) (d : V → ℕ) (v : V)
    (hv : d v + C v < 2) : Z d = 0 := by
  induction h generalizing d with
  | start =>
    apply finish_no
    intro he
    have := he v
    omega
  | @free l C Z w a _ _ ih =>
    simp only [Pi.add_apply] at hv
    rw [leaf_apply, ih d (by omega), ih (d+pt w) (by simp only [Pi.add_apply]; omega)]
    simp
  | @edge l C Z u w c _ hc _ ih =>
    simp only [Pi.add_apply] at hv
    have h1 (t : V) : pt t v ≤ pile t c v := by
      by_cases e : v = t <;> simp [pt,pile,e] <;> omega
    have hu := h1 u
    have hw := h1 w
    unfold link shift
    rw [ih d (by omega), ih (d + (pt u + pt w)) (by simp only [Pi.add_apply]; omega)]
    by_cases h2 : 2 ≤ c
    · have h2' (t : V) : pt t v + pt t v ≤ pile t c v := by
        by_cases e : v = t <;> simp [pt,pile,e] <;> omega
      have hu' := h2' u
      have hw' := h2' w
      rw [ih (d + (pt u + pt w) + (pt u + pt w)) (by simp only [Pi.add_apply]; omega)]
      simp
    · simp [w2,Nat.choose_eq_zero_of_lt (show c < 2 by omega)]

set_option maxHeartbeats 1000000 in
private theorem Net.peel (h : Net N σ l C Z) (v : V) :
    0 < C v →
    ∃ k D Y, k < l ∧ Net N σ k D Y ∧
      ((∃ a, 0 ≤ a ∧ C = D + pt v ∧ Z = leaf v a Y) ∨
       (∃ w c, σ v ≠ σ w ∧ 0 < c ∧ C = D + pile v c + pile w c ∧ Z = link N v w c Y)) := by
  induction h with
  | start => intro hv; simp at hv
  | @free l C Z u a ha h ih =>
    intro hv
    by_cases hu : v = u
    · subst u
      exact ⟨l,C,Z,by omega,h,Or.inl ⟨a,ha,rfl,rfl⟩⟩
    have hc : 0 < C v := by simpa [pt,pile,hu] using hv
    obtain ⟨k,D,Y,hk,hy,casesD⟩ := ih hc
    refine ⟨k+1,D + pt u,leaf u a Y,by omega,Net.free u a ha hy,?_⟩
    rcases casesD with ⟨b,hb,e,f⟩ | ⟨w,c,ne,hc',e,f⟩
    · refine Or.inl ⟨b,hb,by rw [e]; ac_rfl,?_⟩
      rw [f]
      unfold leaf
      exact shift_comm _ _ _ _ _ _ _ _ _
    · refine Or.inr ⟨w,c,ne,hc',by rw [e]; ac_rfl,?_⟩
      rw [f]
      unfold leaf link
      exact shift_comm _ _ _ _ _ _ _ _ _
  | @edge l C Z u w c ne hc h ih =>
    intro hv
    by_cases hu : v = u
    · subst u
      exact ⟨l,C,Z,by omega,h,Or.inr ⟨w,c,ne,hc,rfl,rfl⟩⟩
    by_cases hw : v = w
    · subst w
      exact ⟨l,C,Z,by omega,h,Or.inr ⟨u,c,ne.symm,hc,by ac_rfl,link_rev _ _ _ _ _⟩⟩
    have hc' : 0 < C v := by simpa [pile,hu,hw] using hv
    obtain ⟨k,D,Y,hk,hy,casesD⟩ := ih hc'
    refine ⟨k+1,D + pile u c + pile w c,link N u w c Y,by omega,
      Net.edge u w c ne hc hy,?_⟩
    rcases casesD with ⟨b,hb,e,f⟩ | ⟨t,m,ne',hm,e,f⟩
    · refine Or.inl ⟨b,hb,by rw [e]; ac_rfl,?_⟩
      rw [f]
      unfold leaf link
      exact shift_comm _ _ _ _ _ _ _ _ _
    · refine Or.inr ⟨t,m,ne',hm,by rw [e]; ac_rfl,?_⟩
      rw [f]
      unfold link
      exact shift_comm _ _ _ _ _ _ _ _ _

end Deletion

/-! ## Sharp log-concavity

The rate of a union of two groups follows by completing a square.
Peeling a single group makes the off-diagonal estimate exactly the
opposite-side sign at the two ends of the removed edge. -/

set_option maxHeartbeats 550000 in
private theorem rate_pool (m c : ℕ) (x y : ℝ) (hc : 0 < c) (hx : m = 0 → x = 0) :
    rate m * x^2 + 2*x*y + rate c * y^2 ≤ rate (m+c) * (x+y)^2 := by
  by_cases hm : m = 0
  · simp [hx hm, hm]
  have hp : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero hm)
  have hq : (0 : ℝ) < c := by exact_mod_cast hc
  have he : rate (m+c) * (x+y)^2 - (rate m * x^2 + 2*x*y + rate c * y^2) =
      ((c : ℝ)*x - m*y)^2 / ((m : ℝ)*c*(m+c : ℝ)) := by
    simp only [rate, Nat.cast_add]
    field_simp <;> ring
  apply sub_nonneg.mp
  rw [he]
  positivity

private theorem blend (m c : ℕ) (a x b u y v : ℝ) (hc : 0 < c)
    (hx : m = 0 → x = 0) (hp : 2*a*b ≤ rate m * x^2) (hq : u*b ≤ x*y)
    (hr : 2*v*b ≤ rate c * y^2) :
    2*(a+u+v)*b ≤ rate (m+c) * (x+y)^2 := by
  calc
    _ = 2*a*b + 2*(u*b) + 2*v*b := by ring
    _ ≤ rate m * x^2 + 2*(x*y) + rate c * y^2 :=
      add_le_add (add_le_add hp (mul_le_mul_of_nonneg_left hq (by norm_num))) hr
    _ = rate m * x^2 + 2*x*y + rate c * y^2 := by ring
    _ ≤ _ := rate_pool m c x y hc hx

private theorem edge_diag (N c : ℕ) (x y z : ℝ)
    (h : 2*x*z ≤ rate (N-c) * y^2) :
    2*(w2 N c*z)*(w0 N c*x) ≤ rate c * (w1 N c*y)^2 := by
  calc
    _ = w0 N c * w2 N c * (2*x*z) := by ring
    _ ≤ w0 N c * w2 N c * (rate (N-c) * y^2) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (w0_nn _ _) (w2_nn _ _))
    _ = (ratio N c * rate (N-c)) * (w1 N c*y)^2 := by rw [edge_ratio]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (ratio_cancel _ _) (sq_nonneg _)

section Sharp

variable {V : Type} [Fintype V] [DecidableEq V] {N l : ℕ} {σ : V → Bool}
    {C : V → ℕ} {Z : Mass V}

private def SharpAt (Z : Mass V) (v : V) (m : ℕ) (d : V → ℕ) : Prop :=
  2 * Z d * Z (d+pt v+pt v) ≤ rate m * Z (d+pt v)^2

private theorem SharpAt.mono {m n : ℕ} {v : V} {d : V → ℕ} (h : SharpAt Z v m d)
    (hm : m ≤ n) : SharpAt Z v n d := by
  unfold SharpAt at h ⊢
  exact le_trans h (mul_le_mul_of_nonneg_right (rate_mono hm) (sq_nonneg _))

private theorem sharp_leaf (h : Net N σ l C Z) (v : V) (d : V → ℕ)
    (hd : d v = 0) (a : ℝ) (ih : SharpAt Z v (C v) d) :
    SharpAt (leaf v a Z) v (C v+1) d := by
  have h0 (hm : C v = 0) : Z (d+pt v) = 0 :=
    h.low _ v (by simp [hd,pt,pile,hm])
  have h3 : Z (d+pt v+pt v+pt v) = 0 := h.high _ v (by simp [hd,pt,pile])
  have t := blend (C v) 1 (Z d) (Z (d+pt v)) (Z (d+pt v+pt v))
    (a * Z (d+pt v)) (a * Z (d+pt v+pt v)) 0 (by omega) h0 ih
    (le_of_eq (by ring)) (by simp [rate])
  unfold SharpAt
  simp only [leaf_apply, h3, mul_zero, add_zero]
  simpa only [add_zero] using t

set_option maxHeartbeats 1200000 in
private theorem sharp_edge (h : Net N σ l C Z) (v w : V) (d : V → ℕ)
    (hd : d v = 0) (c : ℕ) (hc : 0 < c) (hs : σ v ≠ σ w)
    (bound : ∀ u, C u ≤ N) (hv : C v < N) (hw : C w < N)
    (ih : SharpAt Z v (C v) d) (jh : SharpAt Z w (N-c) (d+pt v+pt v)) :
    SharpAt (link N v w c Z) v (C v+c) d := by
  let e := d+pt v
  let f := e+pt v
  let g := e+pt w
  let j := f+pt w
  let k := j+pt w
  let p := pt v + pt w
  let a := w0 N c
  let b := w1 N c
  let t := w2 N c
  have ne : v ≠ w := fun eq => hs (congrArg σ eq)
  have h0 (hm : C v = 0) : a * Z e = 0 := by
    rw [h.low e v (by simp [e,hd,pt,pile,hm]), mul_zero]
  have h1 : 2*(a*Z d)*(a*Z f) ≤ rate (C v) * (a*Z e)^2 := by
    change 2 * Z d * Z f ≤ rate (C v) * Z e ^ 2 at ih
    calc
      _ = a^2 * (2 * Z d * Z f) := by ring
      _ ≤ a^2 * (rate (C v) * Z e ^ 2) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = _ := by ring
  have h2 : b*Z g*(a*Z f) ≤ a*Z e*(b*Z j) := by
    have q : Z f * Z g ≤ Z e * Z j := h.sign bound v w hs hv hw e
    calc
      _ = a*b * (Z f * Z g) := by ring
      _ ≤ a*b * (Z e * Z j) :=
        mul_le_mul_of_nonneg_left q (mul_nonneg (w0_nn _ _) (w1_nn _ _))
      _ = _ := by ring
  have h3 : 2*(t*Z k)*(a*Z f) ≤ rate c * (b*Z j)^2 :=
    edge_diag N c (Z f) (Z j) (Z k) jh
  have pool := blend (C v) c (a*Z d) (a*Z e) (a*Z f) (b*Z g) (b*Z j) (t*Z k)
    hc h0 h1 h2 h3
  have eg : d+p = g := by dsimp only [p,g,e]; ac_rfl
  have ek : d+p+p = k := by dsimp only [p,k,j,f,e]; ac_rfl
  have ej : e+p = j := by dsimp only [p,j,f]; ac_rfl
  have he : Z (e+p+p) = 0 := h.high _ v (by simp [e,p,pt,pile,ne,hd])
  have hf : Z (f+p) = 0 := h.high _ v (by simp [f,e,p,pt,pile,ne,hd])
  have hf' : Z (f+p+p) = 0 := h.high _ v (by simp [f,e,p,pt,pile,ne,hd])
  change 2 * (a*Z d+b*Z (d+p)+t*Z (d+p+p)) * (a*Z f+b*Z (f+p)+t*Z (f+p+p)) ≤
    rate (C v+c) * (a*Z e+b*Z (e+p)+t*Z (e+p+p))^2
  rw [he, hf', hf, ek, eg, ej]
  simpa only [mul_zero,add_zero] using pool

set_option maxHeartbeats 800000 in
private theorem sharp_all (N : ℕ) (σ : V → Bool) (l : ℕ) :
    ∀ (C : V → ℕ) (Z : Mass V), Net N σ l C Z → (∀ u, C u ≤ N) →
    ∀ (v : V) (d : V → ℕ), SharpAt Z v (C v) d := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro C Z h bound v d
    by_cases hd : d v = 0
    · by_cases hz : C v = 0
      · have h0 : Z d = 0 := h.low _ v (by simp [hd,hz])
        unfold SharpAt
        rw [h0, mul_zero, zero_mul]
        exact mul_nonneg (rate_nn _) (sq_nonneg _)
      obtain ⟨k,D,Y,hk,hy,hdc⟩ := h.peel v (Nat.pos_of_ne_zero hz)
      rcases hdc with ⟨a,_,rfl,rfl⟩ | ⟨w,c,hs,hc,rfl,rfl⟩
      · have sub (u) : D u ≤ N := by
          have := bound u
          simp only [Pi.add_apply] at this
          omega
        have cap : (D + pt v) v = D v + 1 := by simp [pt,pile]
        rw [cap]
        exact sharp_leaf hy v d hd a (ih k hk D Y hy sub v d)
      · have ne : v ≠ w := fun eq => hs (congrArg σ eq)
        have sub (u) : D u ≤ N := by
          have := bound u
          simp only [Pi.add_apply] at this
          omega
        have cap : (D + pile v c + pile w c) v = D v + c := by simp [pile,ne]
        have cap' : (D + pile v c + pile w c) w = D w + c := by simp [pile,ne.symm]
        have hv := cap.symm.trans_le (bound v)
        have hw := cap'.symm.trans_le (bound w)
        rw [cap]
        exact sharp_edge hy v w d hd c hc hs sub (by omega) (by omega)
          (ih k hk D Y hy sub v d)
          ((ih k hk D Y hy sub w (d+pt v+pt v)).mono (by omega))
    · have high : Z (d+pt v+pt v) = 0 := h.high _ v (by simp [pt,pile] <;> omega)
      unfold SharpAt
      rw [high,mul_zero]
      exact mul_nonneg (rate_nn _) (sq_nonneg _)

end Sharp

/-! ## Inserting one more matched position

Let t be the old matched count of positions, and let n = N-t-1.
The exterior has capacity n at the two terminals. The two matrices
are indexed by zero or one old selection. Two old selections leave
only a constant diagonal term. -/

private theorem odds_minor (a b u v x y : ℝ) (hs : u*v ≤ a*b)
    (hz : y = 0 → a = 0) (hx : x ≠ 0) (r : ℝ) :
    (r*u)*(r*v) ≤ (r*a*(x/y))*(r*b*(y/x)) := by
  calc
    _ = r^2*(u*v) := by ring
    _ ≤ r^2*(a*b) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by
      by_cases hy : y = 0
      · simp [hz hy]
      field_simp <;> ring

private theorem rate_minor (n : ℕ) (a b u v x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 2*u*v ≤ rate n * x^2) :
    (a*u)*(b*v) ≤ (a*x*(((n-1 : ℕ) : ℝ)/2))*(b*x*(1/(n : ℝ))) := by
  have er : rate n = ((n-1 : ℕ) : ℝ) / n := by
    by_cases hn : 1 ≤ n
    · rw [Nat.cast_sub hn, Nat.cast_one] <;> rfl
    · simp [rate, show n = 0 by omega]
  calc
    _ = a*b/2 * (2*u*v) := by ring
    _ ≤ a*b/2 * (rate n*x^2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [er]; ring

set_option maxHeartbeats 550000 in
private theorem gain_zero {N t n : ℕ} (hn : t+1+n = N) (A : ℝ)
    (ha : n < 2 → A = 0) :
    w0 N (t+1)*A = w0 N t*A + w0 N t*A*(2/((n-1 : ℕ) : ℝ)) := by
  by_cases h : 2 ≤ n
  · have hp : (2 : ℝ) ≤ n := by exact_mod_cast h
    have h0 : (n : ℝ) ≠ 0 := by linarith
    have h1 : (n : ℝ)-1 ≠ 0 := by linarith
    have h2 : (n : ℝ)+1 ≠ 0 := by linarith
    unfold w0
    rw [show N-(t+1) = n by omega, show N-t = n+1 by omega,
      Nat.cast_choose_two ℝ n, Nat.cast_choose_two ℝ (n+1)]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (show 1 ≤ n by omega),
      add_sub_cancel_right]
    field_simp <;> ring
  simp [ha (by omega)]

set_option maxHeartbeats 550000 in
private theorem gain_one {N t n : ℕ} (hn : t+1+n = N) (D : ℝ)
    (hd : n = 0 → D = 0) :
    w1 N (t+1)*D = (w0 N t+w1 N t)*D + w0 N t*D*(((n-1 : ℕ) : ℝ)/2) +
      w1 N t*D*(1/(n : ℝ)) := by
  by_cases h : n = 0
  · simp [hd h]
  have hp : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero h)
  unfold w0 w1
  rw [show N-(t+1) = n by omega, show N-t = n+1 by omega, Nat.cast_choose_two ℝ (n+1)]
  simp only [Nat.cast_add, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, add_sub_cancel_right]
  field_simp <;> ring

private theorem gain_two {N t n : ℕ} (hn : t+1+n = N) (G : ℝ) :
    w2 N (t+1)*G = (w1 N t+w2 N t)*G + w1 N t*G*((n : ℝ)/1) := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold w1 w2
  rw [show N-t = n+1 by omega, Nat.cast_choose_two ℝ (t+1), Nat.cast_choose_two ℝ t]
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp <;> ring

set_option maxHeartbeats 1500000 in
private theorem slot_scalar {N t n : ℕ} (hn : t+1+n = N) (K A D G U V E F : ℝ)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hg : 0 ≤ G) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (he : 0 ≤ E) (hf : 0 ≤ F)
    (za : n < 2 → A = 0) (zd : n = 0 → D = 0)
    (s0 : U*V ≤ A*D) (s1 : E*F ≤ D*G)
    (c0 : 2*U*F ≤ rate n * D^2) (c1 : 2*V*E ≤ rate n * D^2)
    (bound : ∀ x : ℝ, K ≤ w0 N t*A + (w0 N t+w1 N t)*D + (w1 N t+w2 N t)*G +
      (w0 N t*U + w1 N t*E)*Real.exp x + (w0 N t*V + w1 N t*F)*Real.exp (-x)) :
    K ≤ w0 N (t+1)*A + w1 N (t+1)*D + w2 N (t+1)*G := by
  let a := w0 N t
  let b := w1 N t
  let m : ℝ := ((n-1 : ℕ) : ℝ)
  have ap : 0 ≤ a := w0_nn _ _
  have bp : 0 ≤ b := w1_nn _ _
  have mp : 0 ≤ m := by unfold m; positivity
  have am : m = 0 → A = 0 := by
    intro h
    have hn' : n-1 = 0 := by exact_mod_cast (show ((n-1 : ℕ) : ℝ) = 0 from h)
    exact za (by omega)
  have dn (h : (n : ℝ) = 0) : D = 0 := zd (by exact_mod_cast h)
  have t0 := odds_minor A D U V 2 m s0 am (by norm_num) a
  have t1 := odds_minor D G E F 1 n s1 dn one_ne_zero b
  have r0 := rate_minor n a b U F D ap bp c0
  have r1 := rate_minor n a b V E D ap bp c1
  have det := merge_minors (a*A*(2/m)) (a*U) (a*V) (a*D*(m/2))
    (b*D*(1/(n : ℝ))) (b*E) (b*F) (b*G*((n : ℝ)/1))
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) t0 t1 r0 r1
  have mainBound := eliminate_field K
    (a*A + (a+b)*D + (b+w2 N t)*G) (a*U+b*E) (a*V+b*F)
    (a*A*(2/m)+b*D*(1/(n : ℝ))) (a*D*(m/2)+b*G*((n : ℝ)/1))
    (by positivity) (by positivity) (by positivity) (by positivity) det bound
  refine mainBound.trans_eq ?_
  rw [gain_zero hn A za, gain_one hn D zd, gain_two hn G]
  dsimp only [a,b,m]
  ring

section Insertion

variable {V : Type} [Fintype V] [DecidableEq V] {N l : ℕ} {σ : V → Bool}
    {C : V → ℕ} {Z : Mass V}

private theorem tilt_split (v w : V) (Y : Mass V) (x : ℝ) :
    leaf v (Real.exp x) (leaf w (Real.exp (-x)) Y) 0 =
      Y 0 + Y (pt v + pt w) + Y (pt v) * Real.exp x + Y (pt w) * Real.exp (-x) := by
  simp only [leaf_apply,zero_add]
  have hx : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  calc
    _ = Y 0 + (Real.exp x * Real.exp (-x)) * Y (pt v + pt w) +
        Y (pt v) * Real.exp x + Y (pt w) * Real.exp (-x) := by ring
    _ = _ := by rw [hx, one_mul]

set_option maxHeartbeats 650000 in
private theorem tilt_sum (h : Net N σ l C Z) (v w : V) (t : ℕ) (x : ℝ) :
    let p := pt v + pt w
    leaf v (Real.exp x) (leaf w (Real.exp (-x)) (link N v w t Z)) 0 =
      w0 N t * Z 0 + (w0 N t+w1 N t) * Z p + (w1 N t+w2 N t) * Z (p+p) +
      (w0 N t * Z (pt v) + w1 N t * Z (p+pt v)) * Real.exp x +
      (w0 N t * Z (pt w) + w1 N t * Z (p+pt w)) * Real.exp (-x) := by
  intro p
  have high (u : V) (hu : 1 ≤ p u) : Z (pt u+p+p) = 0 := by
    apply h.high _ u
    have e : pt u u = 1 := by simp [pt,pile]
    simp only [Pi.add_apply,e]
    omega
  have hv : 1 ≤ p v := by simp [p,pt,pile] <;> omega
  have hw : 1 ≤ p w := by simp [p,pt,pile] <;> omega
  have hp : Z (p+p+p) = 0 := h.high _ v (by simp only [Pi.add_apply]; omega)
  rw [tilt_split]
  have e (d) : link N v w t Z d =
      w0 N t * Z d + w1 N t * Z (d+p) + w2 N t * Z (d+p+p) := rfl
  rw [e 0, zero_add, e p, e (pt v), e (pt w), high v hv, high w hw, hp,
    add_comm (pt v) p, add_comm (pt w) p]
  ring

set_option maxHeartbeats 720000 in
private theorem Net.insert_bound (h : Net N σ l C Z) (bound : ∀ u, C u ≤ N)
    (v w : V) (hs : σ v ≠ σ w) (t n : ℕ) (hn : t+1+n = N)
    (hv : C v = n) (hw : C w = n) (K : ℝ)
    (tilt : ∀ x, K ≤ leaf v (Real.exp x) (leaf w (Real.exp (-x)) (link N v w t Z)) 0) :
    K ≤ link N v w (t+1) Z 0 := by
  let p := pt v + pt w
  have ne : v ≠ w := fun e => hs (congrArg σ e)
  have za (hn' : n < 2) : Z 0 = 0 := h.low _ v (by simp [hv,hn'])
  have zd (hn' : n = 0) : Z p = 0 := h.low _ v (by simp [p,pt,pile,ne,hv,hn'])
  have sign := h.sign bound v w hs (by omega) (by omega)
  have s0 : Z (pt v) * Z (pt w) ≤ Z 0 * Z p := by
    simpa only [zero_add] using sign 0
  have s1 : Z (p+pt v) * Z (p+pt w) ≤ Z p * Z (p+p) := by
    simpa only [add_assoc p (pt v) (pt w)] using sign p
  have c0 : 2 * Z (pt v) * Z (p+pt w) ≤ rate n * Z p^2 := by
    simpa only [SharpAt,hw,p] using sharp_all N σ l C Z h bound w (pt v)
  have c1 : 2 * Z (pt w) * Z (p+pt v) ≤ rate n * Z p^2 := by
    have hj := sharp_all N σ l C Z h bound v (pt w)
    unfold SharpAt at hj
    rw [hv, add_comm (pt w) (pt v)] at hj
    exact hj
  have eq : link N v w (t+1) Z 0 =
      w0 N (t+1) * Z 0 + w1 N (t+1) * Z p + w2 N (t+1) * Z (p+p) := by
    simp only [link,shift,p,zero_add]
  rw [eq]
  refine slot_scalar hn K (Z 0) (Z p) (Z (p+p)) (Z (pt v)) (Z (pt w))
    (Z (p+pt v)) (Z (p+pt w)) (h.pos _) (h.pos _) (h.pos _) (h.pos _) (h.pos _)
    (h.pos _) (h.pos _) za zd s0 s1 c0 c1 ?_
  exact fun x => (tilt x).trans_eq (tilt_sum h v w t x)

end Insertion

/-! ## Count vectors on the matched groups -/

private def cell (N c k : ℕ) : ℝ :=
  (N.choose 2 : ℝ) * (c.choose k : ℝ) / ((N-c).choose (2-k) : ℝ)

private def tally {I E : Type} [DecidableEq E] (q : I → E) (T : Finset I) : E → ℕ :=
  fun e => #{i ∈ T | q i = e}

private def slots {I V : Type} [DecidableEq V] (r : I → V) (T : Finset I) : V → ℕ :=
  ∑ i ∈ T, pt (r i)

private def flow {E V : Type} [DecidableEq V] (r s : E → V) (U : Finset E)
    (b : E → ℕ) : V → ℕ :=
  ∑ e ∈ U, (pile (r e) (b e) + pile (s e) (b e))

private def vectors {E : Type} [Fintype E] [DecidableEq E] (U : Finset E) :
    Finset (E → Fin 3) :=
  univ.filter fun g => ∀ e, e ∉ U → g e = 0

private def pack {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (N : ℕ) (r s : E → V) (U : Finset E) (b : E → ℕ) : Mass V :=
  fun d => ∑ g ∈ vectors U, (∏ e ∈ U, cell N (b e) (g e).val) *
    finish (d + flow r s U (fun e => (g e).val))

section Matched

variable {I E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]

private theorem slots_apply (r : I → V) (T : Finset I) (v : V) :
    slots r T v = #{i ∈ T | r i = v} := by
  unfold slots
  rw [Finset.sum_apply, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [pt,pile,eq_comm]

private theorem slots_insert [DecidableEq I] (r : I → V) (T : Finset I) (u : I) (hu : u ∉ T) :
    slots r (insert u T) = pt (r u) + slots r T := sum_insert hu

private theorem flow_insert (r s : E → V) (b : E → ℕ) (U : Finset E) (e : E)
    (he : e ∉ U) :
    flow r s (insert e U) b = (pile (r e) (b e) + pile (s e) (b e)) + flow r s U b :=
  sum_insert he

private theorem flow_tally (r s : E → V) (q : I → E) (T : Finset I) :
    flow r s univ (tally q T) = slots (fun i => r (q i)) T + slots (fun i => s (q i)) T := by
  have eq (f : E → V) :
      (∑ e, pile (f e) (tally q T e)) = slots (fun i => f (q i)) T := by
    funext v
    rw [Finset.sum_apply, slots_apply]
    simp only [pile, tally, ← sum_filter]
    rw [sum_card_fiberwise_eq_card_filter]
    exact congrArg Finset.card (filter_congr fun i _ => by simp [eq_comm])
  unfold flow
  rw [sum_add_distrib, eq, eq]

private theorem mem_vectors (U : Finset E) (g : E → Fin 3) :
    g ∈ vectors U ↔ ∀ e, e ∉ U → g e = 0 := by simp [vectors]

private theorem sum_vectors (U : Finset E) (e : E) (he : e ∉ U) (F : (E → Fin 3) → ℝ) :
    (∑ g ∈ vectors (insert e U), F g) =
      ∑ i : Fin 3, ∑ g ∈ vectors U, F (Function.update g e i) := by
  rw [← sum_product' (univ : Finset (Fin 3)) (vectors U)
    (fun i g => F (Function.update g e i))]
  symm
  refine sum_bij (fun p _ => Function.update p.2 e p.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rw [mem_vectors]
    intro j hj
    have hne : j ≠ e := fun h => hj (mem_insert.mpr (Or.inl h))
    rw [Function.update_of_ne hne]
    exact (mem_vectors _ _).mp (mem_product.mp hp).2 j (fun h => hj (mem_insert_of_mem h))
  · intro p hp q hq h
    apply Prod.ext
    · simpa using congrFun h e
    · funext j
      by_cases hj : j = e
      · subst j
        exact ((mem_vectors _ _).mp (mem_product.mp hp).2 e he).trans
          ((mem_vectors _ _).mp (mem_product.mp hq).2 e he).symm
      · simpa only [Function.update_of_ne hj] using congrFun h j
  · intro g hg
    refine ⟨(g e,Function.update g e 0),mem_product.mpr ⟨mem_univ _,?_⟩,?_⟩
    · apply (mem_vectors _ _).mpr
      intro j hj
      change Function.update g e 0 j = 0
      by_cases hne : j = e
      · subst j
        simp
      · rw [Function.update_of_ne hne]
        exact (mem_vectors _ _).mp hg j (by simp [hne,hj])
    · funext j
      change Function.update (Function.update g e 0) e (g e) j = g j
      by_cases hne : j = e
      · subst j
        simp
      · simp only [Function.update_of_ne hne]

private theorem pack_congr (N : ℕ) (r s : E → V) (U : Finset E) {b b' : E → ℕ}
    (h : ∀ e ∈ U, b e = b' e) : pack N r s U b = pack N r s U b' := by
  funext d
  unfold pack
  apply sum_congr rfl
  intro g _
  exact congrArg (fun t : ℝ => t * finish (d + flow r s U (fun e => (g e).val)))
    (prod_congr rfl fun e he => by rw [h e he])

private theorem pack_empty (N : ℕ) (r s : E → V) (b : E → ℕ) :
    pack N r s ∅ b = finish := by
  have e : vectors (∅ : Finset E) = {(fun _ => 0)} := by
    ext g
    rw [mem_vectors,mem_singleton]
    constructor
    · intro hg
      exact funext fun i => hg i (notMem_empty _)
    · rintro rfl i _
      rfl
  funext d
  simp [pack, e, flow]

private theorem pile_two (v w : V) :
    pile v 2 + pile w 2 = (pt v + pt w) + (pt v + pt w) := by
  funext u
  simp only [Pi.add_apply,pt,pile]
  split_ifs <;> omega

set_option maxHeartbeats 1200000 in
private theorem pack_insert (N : ℕ) (r s : E → V) (U : Finset E) (b : E → ℕ)
    (e : E) (he : e ∉ U) :
    pack N r s (insert e U) b = link N (r e) (s e) (b e) (pack N r s U b) := by
  funext d
  calc
    _ = ∑ i : Fin 3, cell N (b e) i.val *
        pack N r s U b (d + (pile (r e) i.val + pile (s e) i.val)) := by
      unfold pack
      rw [sum_vectors U e he]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro g _
      have p :
          (∏ j ∈ U, cell N (b j) (Function.update g e i j).val) =
          ∏ j ∈ U, cell N (b j) (g j).val := by
        apply prod_congr rfl
        intro j hj
        have hne : j ≠ e := by rintro rfl; contradiction
        rw [Function.update_of_ne hne]
      have f : flow r s U (fun j => (Function.update g e i j).val) =
          flow r s U (fun j => (g j).val) := by
        unfold flow
        apply sum_congr rfl
        intro j hj
        have hne : j ≠ e := by rintro rfl; contradiction
        dsimp only
        rw [Function.update_of_ne hne]
      rw [prod_insert he, flow_insert _ _ _ _ _ he, Function.update_self, p, f,
        add_assoc d, mul_assoc]
    _ = _ := by
      have h0 (v : V) : pile v 0 = 0 := by funext u; simp [pile]
      have e0 : cell N (b e) 0 = w0 N (b e) := by simp [cell,w0]
      have e1 : cell N (b e) 1 = w1 N (b e) := by simp [cell,w1]
      have e2 : cell N (b e) 2 = w2 N (b e) := by simp [cell,w2]
      rw [Fin.sum_univ_three]
      simp only [show (0 : Fin 3).val = 0 by rfl, show (1 : Fin 3).val = 1 by rfl,
        show (2 : Fin 3).val = 2 by rfl, e0, e1, e2, h0, zero_add, add_zero,
        pile_two, link, shift, pt, add_assoc]

private theorem link_zero (N : ℕ) (hn : 2 ≤ N) (v w : V) (Z : Mass V) :
    link N v w 0 Z = Z := by
  have h0 : (N.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  funext d
  simp [link,shift,w0,w1,w2,h0,Nat.choose_eq_zero_of_lt (show 0 < 2 by omega)]

private theorem pack_zero (N : ℕ) (hn : 2 ≤ N) (r s : E → V) (U : Finset E) :
    pack N r s U (fun _ => 0) = finish := by
  induction U using Finset.induction_on with
  | empty => exact pack_empty _ _ _ _
  | insert e U he ih =>
    rw [pack_insert _ _ _ _ _ _ he, link_zero _ hn, ih]

private theorem pack_net (N : ℕ) (hn : 2 ≤ N) (σ : V → Bool) (r s : E → V)
    (hs : ∀ e, σ (r e) ≠ σ (s e)) (U : Finset E) (b : E → ℕ) :
    ∃ l, Net N σ l (flow r s U b) (pack N r s U b) := by
  induction U using Finset.induction_on with
  | empty =>
    rw [pack_empty]
    simp only [flow, sum_empty]
    exact ⟨0,Net.start⟩
  | insert e U he ih =>
    obtain ⟨l,h⟩ := ih
    rw [pack_insert _ _ _ _ _ _ he, flow_insert _ _ _ _ _ he]
    by_cases hz : b e = 0
    · have h0 (v : V) : pile v 0 = 0 := by funext u; simp [pile]
      simp only [hz, link_zero N hn, h0, zero_add]
      exact ⟨l,h⟩
    · rw [add_comm (pile (r e) _ + pile (s e) _), ← add_assoc]
      exact ⟨l+1,Net.edge _ _ _ (hs e) (Nat.pos_of_ne_zero hz) h⟩

end Matched

/-! ## The independent free positions -/

private def loose {I V : Type} [DecidableEq V] (r : I → V) (z : I → ℝ)
    (U : Finset I) (Z : Mass V) : Mass V :=
  fun d => ∑ A ∈ U.powerset, Real.exp (∑ i ∈ A, z i) * Z (d + slots r A)

section Free

variable {I V : Type} [DecidableEq I] [DecidableEq V]

private theorem loose_empty (r : I → V) (z : I → ℝ) (Z : Mass V) :
    loose r z ∅ Z = Z := by
  funext d
  simp [loose,slots]

private theorem loose_insert (r : I → V) (z : I → ℝ) (U : Finset I) (u : I)
    (hu : u ∉ U) (Z : Mass V) :
    loose r z (insert u U) Z = leaf (r u) (Real.exp (z u)) (loose r z U Z) := by
  funext d
  rw [leaf_apply]
  unfold loose
  rw [sum_powerset_insert hu, mul_sum]
  refine congrArg (fun t : ℝ => loose r z U Z d + t) ?_
  apply sum_congr rfl
  intro A hA
  have hn : u ∉ A := fun h => hu (mem_powerset.mp hA h)
  rw [sum_insert hn, Real.exp_add, slots_insert _ _ _ hn, add_assoc d, mul_assoc]

private theorem loose_congr (r : I → V) {z z' : I → ℝ} (U : Finset I)
    (h : ∀ i ∈ U, z i = z' i) (Z : Mass V) :
    loose r z U Z = loose r z' U Z := by
  funext d
  unfold loose
  apply sum_congr rfl
  intro A hA
  have eq : (∑ i ∈ A, z i) = ∑ i ∈ A, z' i :=
    sum_congr rfl fun i hi => h i (mem_powerset.mp hA hi)
  rw [eq]

private theorem loose_shift (r : I → V) (z : I → ℝ) (U : Finset I) (p : V → ℕ)
    (a b c : ℝ) (Z : Mass V) :
    loose r z U (shift p a b c Z) = shift p a b c (loose r z U Z) := by
  induction U using Finset.induction_on with
  | empty => rw [loose_empty,loose_empty]
  | insert u U hu ih =>
    rw [loose_insert _ _ _ _ hu,loose_insert _ _ _ _ hu,ih]
    unfold leaf
    exact shift_comm _ _ _ _ _ _ _ _ _

private theorem loose_leaf (r : I → V) (z : I → ℝ) (U : Finset I) (v : V) (a : ℝ)
    (Z : Mass V) :
    loose r z U (leaf v a Z) = leaf v a (loose r z U Z) :=
  loose_shift r z U (pt v) 1 a 0 Z

private theorem loose_link (r : I → V) (z : I → ℝ) (U : Finset I) (N : ℕ)
    (v w : V) (c : ℕ) (Z : Mass V) :
    loose r z U (link N v w c Z) = link N v w c (loose r z U Z) :=
  loose_shift r z U (pt v + pt w) (w0 N c) (w1 N c) (w2 N c) Z

private theorem loose_net {N : ℕ} {σ : V → Bool} {C : V → ℕ} {Z : Mass V}
    (r : I → V) (z : I → ℝ) (U : Finset I) (h : ∃ l, Net N σ l C Z) :
    ∃ l, Net N σ l (C + slots r U) (loose r z U Z) := by
  induction U using Finset.induction_on with
  | empty =>
    rw [loose_empty]
    simpa [slots] using h
  | insert u U hu ih =>
    obtain ⟨l,hl⟩ := ih
    rw [loose_insert _ _ _ _ hu,slots_insert _ _ _ hu,add_comm (pt (r u)),← add_assoc]
    exact ⟨l+1, Net.free (r u) _ (Real.exp_pos _).le hl⟩

end Free

private def stage {I E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (N : ℕ) (r s : E → V) (q : I → E) (T U : Finset I) (z : I → ℝ) : Mass V :=
  loose (fun i => r (q i)) z U
    (loose (fun i => s (q i)) (fun i => -z i) U (pack N r s univ (tally q T)))

private def outside {I E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (N : ℕ) (r s : E → V) (q : I → E) (T U : Finset I) (u : I) (z : I → ℝ) : Mass V :=
  loose (fun i => r (q i)) z U
    (loose (fun i => s (q i)) (fun i => -z i) U
      (pack N r s (univ.erase (q u)) (tally q T)))

section Stage

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  [Fintype V] [DecidableEq V]

private theorem pack_out (N : ℕ) (r s : E → V) (e : E) (b : E → ℕ) :
    pack N r s univ b = link N (r e) (s e) (b e) (pack N r s (univ.erase e) b) := by
  have h := pack_insert N r s (univ.erase e) b e (notMem_erase _ _)
  rw [insert_erase (mem_univ _)] at h
  exact h

private theorem stage_before (N : ℕ) (r s : E → V) (q : I → E)
    (T U : Finset I) (u : I) (z : I → ℝ) (hu : u ∉ U) (x : ℝ) :
    stage N r s q T (insert u U) (Function.update z u x) =
      leaf (r (q u)) (Real.exp x) (leaf (s (q u)) (Real.exp (-x))
        (link N (r (q u)) (s (q u)) (tally q T (q u)) (outside N r s q T U u z))) := by
  have he (i) (hi : i ∈ U) : Function.update z u x i = z i :=
    Function.update_of_ne (show i ≠ u by rintro rfl; contradiction) _ _
  have hn (i) (hi : i ∈ U) : -Function.update z u x i = -z i := by rw [he i hi]
  unfold stage outside
  rw [loose_insert _ _ _ _ hu,loose_insert _ _ _ _ hu,Function.update_self,
    loose_congr _ U he,loose_congr _ U hn,loose_leaf,pack_out N r s (q u),
    loose_link,loose_link]

private theorem stage_after (N : ℕ) (r s : E → V) (q : I → E)
    (T U : Finset I) (u : I) (z : I → ℝ) (ht : u ∉ T) :
    stage N r s q (insert u T) U z =
      link N (r (q u)) (s (q u)) (tally q T (q u) + 1) (outside N r s q T U u z) := by
  have eq : tally q (insert u T) (q u) = tally q T (q u) + 1 := by
    have h : u ∉ T.filter (fun i => q i = q u) := fun h => ht (mem_filter.mp h).1
    simp [tally,filter_insert,card_insert_of_notMem h]
  have other (e) (he : e ∈ univ.erase (q u)) :
      tally q (insert u T) e = tally q T e := by
    have hn : q u ≠ e := (mem_erase.mp he).1.symm
    simp [tally,filter_insert,hn]
  unfold stage outside
  rw [pack_out N r s (q u),eq,pack_congr N r s _ other,loose_link,loose_link]

private theorem outside_net (N : ℕ) (hn : 2 ≤ N) (σ : V → Bool) (r s : E → V)
    (hs : ∀ e, σ (r e) ≠ σ (s e)) (q : I → E)
    (T U : Finset I) (u : I) (z : I → ℝ) :
    ∃ l, Net N σ l (flow r s (univ.erase (q u)) (tally q T) +
      slots (fun i => s (q i)) U + slots (fun i => r (q i)) U) (outside N r s q T U u z) :=
  loose_net (fun i => r (q i)) z U (loose_net (fun i => s (q i)) (fun i => -z i) U
    (pack_net N hn σ r s hs (univ.erase (q u)) (tally q T)))

private theorem split_slots (a : I → V) (T U : Finset I) (u : I)
    (ht : u ∉ T) (hu : u ∉ U) (hdis : Disjoint (insert u T) U)
    (hall : insert u T ∪ U = univ) :
    slots a univ = pt (a u) + (slots a T + slots a U) := by
  have hd : Disjoint T U := disjoint_left.mpr fun _ h =>
    disjoint_left.mp hdis (mem_insert_of_mem h)
  have he : insert u (T ∪ U) = (univ : Finset I) := by
    rw [← hall]
    ext i
    simp only [mem_insert,mem_union]
    tauto
  have hnu : u ∉ T ∪ U := by simp [ht,hu]
  rw [← he,slots_insert _ _ _ hnu]
  unfold slots
  rw [sum_union hd]

private theorem outside_capacity (r s : E → V) (q : I → E)
    (T U : Finset I) (u : I) (ht : u ∉ T) (hu : u ∉ U)
    (hd : Disjoint (insert u T) U) (hall : insert u T ∪ U = univ) :
    let a := fun i => r (q i)
    let b := fun i => s (q i)
    let t := tally q T (q u)
    (flow r s (univ.erase (q u)) (tally q T) + slots b U + slots a U) +
      (pile (a u) t + pile (b u) t) + (pt (a u) + pt (b u)) = slots a univ + slots b univ := by
  intro a b t
  have he := flow_insert r s (tally q T) (univ.erase (q u)) (q u) (notMem_erase _ _)
  rw [insert_erase (mem_univ _),flow_tally] at he
  change slots a T + slots b T = (pile (a u) t + pile (b u) t) +
    flow r s (univ.erase (q u)) (tally q T) at he
  rw [split_slots a T U u ht hu hd hall,split_slots b T U u ht hu hd hall]
  calc
    _ = ((pile (a u) t + pile (b u) t) + flow r s (univ.erase (q u)) (tally q T)) +
        (slots a U + slots b U) + (pt (a u) + pt (b u)) := by ac_rfl
    _ = _ := by rw [← he]; ac_rfl

set_option maxHeartbeats 1100000 in
private theorem stage_step (N : ℕ) (hn : 2 ≤ N) (σ : V → Bool) (r s : E → V)
    (hs : ∀ e, σ (r e) ≠ σ (s e)) (q : I → E)
    (cap : ∀ y, (slots (fun i => r (q i)) univ + slots (fun i => s (q i)) univ) y = N)
    (T U : Finset I) (u : I) (ht : u ∉ T) (hd : Disjoint (insert u T) U)
    (hall : insert u T ∪ U = univ) (K : ℝ)
    (bound : ∀ z, K ≤ stage N r s q T (insert u U) z 0) (z : I → ℝ) :
    K ≤ stage N r s q (insert u T) U z 0 := by
  have hu : u ∉ U := disjoint_left.mp hd (mem_insert_self _ _)
  let t := tally q T (q u)
  let v := r (q u)
  let w := s (q u)
  let C := flow r s (univ.erase (q u)) (tally q T) + slots (fun i => s (q i)) U +
    slots (fun i => r (q i)) U
  have he := outside_capacity r s q T U u ht hu hd hall
  have tot (y) : C y + (pile v t y + pile w t y) + (pt v y + pt w y) = N :=
    (congrFun he y).trans (cap y)
  have sub (y) : C y ≤ N := by have := tot y; omega
  have ne : v ≠ w := fun eq => hs (q u) (congrArg σ eq)
  have atv : C v + t + 1 = N := by simpa [pt,pile,ne] using tot v
  have atw : C w + t + 1 = N := by simpa [pt,pile,ne.symm] using tot w
  obtain ⟨l,hl⟩ := outside_net N hn σ r s hs q T U u z
  rw [stage_after N r s q T U u z ht]
  have htC : t+1+C v = N := by omega
  have hwC : C w = C v := by omega
  refine hl.insert_bound sub v w (hs (q u)) t (C v) htC rfl hwC K ?_
  intro x
  have hx := bound (Function.update z u x)
  rw [stage_before N r s q T U u z hu x] at hx
  exact hx

private theorem all_stages (N : ℕ) (hn : 2 ≤ N) (σ : V → Bool) (r s : E → V)
    (hs : ∀ e, σ (r e) ≠ σ (s e)) (q : I → E)
    (cap : ∀ y, (slots (fun i => r (q i)) univ + slots (fun i => s (q i)) univ) y = N)
    (K : ℝ) (base : ∀ z, K ≤ stage N r s q ∅ univ z 0) :
    K ≤ pack N r s univ (tally q univ) 0 := by
  have go (T U : Finset I) (hd : Disjoint T U) (hall : T ∪ U = univ) :
      ∀ z, K ≤ stage N r s q T U z 0 := by
    induction T using Finset.induction_on generalizing U with
    | empty =>
      have hU : U = univ := by simpa using hall
      rw [hU]
      exact base
    | insert u T ht ih =>
      have d : Disjoint T (insert u U) := by
        apply disjoint_left.mpr
        intro i hi h
        rcases mem_insert.mp h with he | hj
        · exact ht (he ▸ hi)
        · exact disjoint_left.mp hd (mem_insert_of_mem hi) hj
      have a : T ∪ insert u U = univ := by
        rw [← hall]
        ext i
        simp only [mem_union,mem_insert]
        tauto
      exact stage_step N hn σ r s hs q cap T U u ht hd hall K (ih _ d a)
  have h := go univ ∅ (by simp) (by simp) (fun _ => 0)
  simpa only [stage,loose_empty] using h

end Stage

/-! ## Initial choices, final counts and enumeration -/

private def rowV {E R : Type} (S : Type) (r : E → R) (e : E) : R ⊕ S :=
  Sum.inl (r e)

private def colV {E S : Type} (R : Type) (s : E → S) (e : E) : R ⊕ S :=
  Sum.inr (s e)

private def side {R S : Type} : R ⊕ S → Bool := Sum.elim (fun _ => false) (fun _ => true)

section Evaluation

variable {I E R S Ω : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] [Fintype Ω]

private theorem initial_finish (r : I → R) (s : I → S) (A B : Finset I) :
    finish (slots (rowV S r) A + slots (colV R s) B) =
      if ((∀ v, #{i ∈ A | r i = v} = 2) ∧ (∀ v, #{i ∈ B | s i = v} = 2))
      then 1 else 0 := by
  have eq : (∀ v, (slots (rowV S r) A + slots (colV R s) B) v = 2) ↔
      ((∀ v, #{i ∈ A | r i = v} = 2) ∧ (∀ v, #{i ∈ B | s i = v} = 2)) := by
    constructor
    · intro h
      constructor
      · intro v
        simpa [slots_apply,rowV,colV] using h (Sum.inl v)
      · intro v
        simpa [slots_apply,rowV,colV] using h (Sum.inr v)
    · rintro ⟨ha,hb⟩ (v | v)
      · simpa [slots_apply,rowV,colV] using ha v
      · simpa [slots_apply,rowV,colV] using hb v
  by_cases h : (∀ v, #{i ∈ A | r i = v} = 2) ∧ (∀ v, #{i ∈ B | s i = v} = 2)
  · rw [finish_yes _ (eq.mpr h), if_pos h]
  · rw [finish_no _ (mt eq.mp h), if_neg h]

private theorem initial_bound (N : ℕ) (hn : 2 ≤ N) (r : E → R) (s : E → S)
    (q : I → E) (hr : ∀ v, #{i | r (q i) = v} = N)
    (hs : ∀ v, #{i | s (q i) = v} = N) (z : I → ℝ) :
    (N.choose 2 : ℝ) ^ (Fintype.card R + Fintype.card S) ≤
      stage N (rowV S r) (colV R s) q ∅ univ z 0 := by
  let a (i : I) := r (q i)
  let b (i : I) := s (q i)
  have h := initial_pair 2 N (by omega) hn a b hr hs z
  refine h.trans_eq ?_
  have empty : tally q ∅ = (fun _ => 0) := by funext e; simp [tally]
  unfold stage
  rw [empty, pack_zero N hn, sum_filter, ← univ_product_univ, sum_product]
  change _ = loose (rowV S a) z univ (loose (colV R b) (fun i => -z i) univ finish) 0
  simp only [loose,powerset_univ,zero_add,mul_sum,sum_neg_distrib]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro B _
  rw [initial_finish]
  by_cases h : (∀ v, #{i ∈ A | a i = v} = 2) ∧ (∀ v, #{i ∈ B | b i = v} = 2)
  · simp only [if_pos h,sub_eq_add_neg,Real.exp_add,mul_one]
  · simp only [if_neg h,mul_zero]

private theorem matched_bound (N : ℕ) (hn : 2 ≤ N) (r : E → R) (s : E → S)
    (q : I → E) (hr : ∀ v, #{i | r (q i) = v} = N)
    (hs : ∀ v, #{i | s (q i) = v} = N) :
    (N.choose 2 : ℝ) ^ (Fintype.card R + Fintype.card S) ≤
      pack N (rowV S r) (colV R s) univ (tally q univ) 0 := by
  refine all_stages N hn side (rowV S r) (colV R s) (fun _ => by change false ≠ true; decide) q ?_ _
    (initial_bound N hn r s q hr hs)
  rintro (v | v)
  · simpa [slots_apply,rowV,colV] using hr v
  · simpa [slots_apply,rowV,colV] using hs v

private theorem flow_margins (r : E → R) (s : E → S) (b : E → ℕ)
    (hb : ∀ v, flow (rowV S r) (colV R s) univ b v = 2) :
    (∀ v, (∑ e : {e // r e = v}, b e.val) = 2) ∧
    (∀ v, (∑ e : {e // s e = v}, b e.val) = 2) := by
  constructor
  · intro v
    let U := univ.filter fun e => r e = v
    have hm (e) : e ∈ U ↔ r e = v := by simp [U]
    rw [← Finset.sum_subtype U hm b]
    have h := hb (Sum.inl v)
    simpa [U,flow,Finset.sum_apply,pile,rowV,colV,sum_filter,eq_comm] using h
  · intro v
    let U := univ.filter fun e => s e = v
    have hm (e) : e ∈ U ↔ s e = v := by simp [U]
    rw [← Finset.sum_subtype U hm b]
    have h := hb (Sum.inr v)
    simpa [U,flow,Finset.sum_apply,pile,rowV,colV,sum_filter,eq_comm] using h

set_option maxHeartbeats 1200000 in
private theorem cover_bound (N : ℕ) (r : E → R) (s : E → S) (b : E → ℕ)
    (g : Ω → E → ℕ)
    (hc : ∀ z : E → ℕ, (∀ v, (∑ e : {e // r e = v}, z e.val) = 2) →
      (∀ v, (∑ e : {e // s e = v}, z e.val) = 2) →
      (∀ e, z e ≤ b e) → ∃ j, ∀ e, g j e = z e) :
    pack N (rowV S r) (colV R s) univ b 0 ≤ ∑ j, ∏ e, cell N (b e) (g j e) := by
  let wt (z : E → ℕ) := ∏ e, cell N (b e) (z e)
  let ok (z : E → Fin 3) (j : Ω) := ∀ e, g j e = (z e).val
  have pos (z) : 0 ≤ wt z := prod_nonneg fun _ _ => by unfold cell; positivity
  have pos' (z j) : 0 ≤ if ok z j then wt (g j) else 0 := by
    split
    · exact pos _
    · exact le_rfl
  unfold pack
  calc
    _ ≤ ∑ z ∈ vectors (univ : Finset E), ∑ j, if ok z j then wt (g j) else 0 := by
      apply sum_le_sum
      intro z _
      let y (e : E) := (z e).val
      let F := flow (rowV S r) (colV R s) univ y
      have nn := sum_nonneg (s := univ) fun j _ => pos' z j
      change wt y * finish (0 + F) ≤ _
      rw [zero_add]
      by_cases hf : ∀ v, F v = 2
      · have hfinish := finish_yes F hf
        rw [hfinish,mul_one]
        by_cases hle : ∀ e, y e ≤ b e
        · obtain ⟨hr,hs⟩ := flow_margins r s y hf
          obtain ⟨j,hj⟩ := hc y hr hs hle
          have he : g j = y := funext hj
          have h₁ := single_le_sum (f := fun i => if ok z i then wt (g i) else 0)
            (fun i _ => pos' z i) (mem_univ j)
          rwa [if_pos (show ok z j from hj),he] at h₁
        · obtain ⟨e,he⟩ := not_forall.mp hle
          have ez : wt y = 0 := by
            unfold wt
            apply prod_eq_zero (mem_univ e)
            simp [cell,Nat.choose_eq_zero_of_lt (lt_of_not_ge he)]
          rw [ez]
          exact nn
      · have hfinish := finish_no F hf
        rw [hfinish,mul_zero]
        exact nn
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      let H := (vectors (univ : Finset E)).filter fun z => ok z j
      have ch : H.card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        have ax : ok x j := (mem_filter.mp hx).2
        have ay : ok y j := (mem_filter.mp hy).2
        exact funext fun e => Fin.ext ((ax e).symm.trans (ay e))
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      change (H.card : ℝ) * wt (g j) ≤ wt (g j)
      exact (mul_le_mul_of_nonneg_right (show (H.card : ℝ) ≤ 1 by exact_mod_cast ch)
        (pos _)).trans_eq (one_mul _)

end Evaluation

private theorem slot_count {E : Type} [Fintype E] [DecidableEq E] (b : E → ℕ) (e : E) :
    #{i : (Σ a : E, Fin (b a)) | i.1 = e} = b e := by
  rw [card_eq_sum_ones, sum_filter, Fintype.sum_sigma, sum_eq_single e]
  · simp
  · intro j _ h
    simp [h]
  · simp

private theorem count_vertex {I E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (q : I → E) (r : E → V) (A : Finset I) (v : V) :
    (∑ e : {e // r e = v}, #{i ∈ A | q i = e.val}) = #{i ∈ A | r (q i) = v} := by
  let B := univ.filter fun e => r e = v
  have hB (e : E) : e ∈ B ↔ r e = v := by simp [B]
  calc
    _ = ∑ e ∈ B, #{i ∈ A | q i = e} := by
      symm
      exact Finset.sum_subtype B hB (fun e => #{i ∈ A | q i = e})
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact congrArg Finset.card (Finset.filter_congr fun i _ => hB (q i))

set_option maxHeartbeats 1000000 in
private theorem count_bound {E R S Ω : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] [Fintype Ω]
    (N : ℕ) (hn : 2 ≤ N) (b : E → ℕ) (r : E → R) (s : E → S)
    (hr : ∀ v, (∑ e : {e // r e = v}, b e.val) = N)
    (hs : ∀ v, (∑ e : {e // s e = v}, b e.val) = N)
    (g : Ω → E → ℕ)
    (hc : ∀ z : E → ℕ, (∀ v, (∑ e : {e // r e = v}, z e.val) = 2) →
      (∀ v, (∑ e : {e // s e = v}, z e.val) = 2) →
      (∀ e, z e ≤ b e) → ∃ j, ∀ e, g j e = z e) :
    (N.choose 2 : ℚ) ^ (Fintype.card R + Fintype.card S) ≤
      ∑ j, ∏ e, (N.choose 2 : ℚ) * ((b e).choose (g j e) : ℚ) /
        ((N - b e).choose (2 - g j e) : ℚ) := by
  let I := Σ e : E, Fin (b e)
  let q : I → E := fun i => i.1
  have hb (e) : #{i | q i = e} = b e := slot_count b e
  have hrow (v) : #{i | r (q i) = v} = N := by
    rw [← count_vertex q r univ]
    simpa only [hb] using hr v
  have hcol (v) : #{i | s (q i) = v} = N := by
    rw [← count_vertex q s univ]
    simpa only [hb] using hs v
  have closed := matched_bound N hn r s q hrow hcol
  have ht : tally q univ = b := funext hb
  rw [ht] at closed
  have h := closed.trans (cover_bound N r s b g hc)
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_pow, Rat.cast_sum, Rat.cast_prod, Rat.cast_div, Rat.cast_mul,
    Rat.cast_natCast, cell] using h

/-! Incidence conversion. The multiset lemmas in this section are taken
from @edjez's proof of the balanced case, with the member subtypes inlined. -/

section Incidence
variable {E : Type*} {T : Multiset (Multiset E)} {U : Multiset E}

private theorem mem_total {v : Multiset E} (hTU : T.sum = U) (hv : v ∈ T) {e : E}
    (he : e ∈ v) : e ∈ U := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons]
  exact Multiset.mem_add.mpr (Or.inl he)

private theorem exists_block {e : E} (he : e ∈ T.sum) : ∃ v ∈ T, e ∈ v := by
  induction T using Multiset.induction_on with
  | empty => simp at he
  | cons v T ih =>
    rcases Multiset.mem_add.mp (Multiset.sum_cons v T ▸ he) with hv | ht
    · exact ⟨v, Multiset.mem_cons_self _ _, hv⟩
    · obtain ⟨w, hw, hew⟩ := ih ht
      exact ⟨w, Multiset.mem_cons_of_mem hw, hew⟩

private theorem eq_block_of_mem {v w : Multiset E} {e : E} (hTU : T.sum = U)
    (hU : U.Nodup) (hv : v ∈ T) (hw : w ∈ T) (hev : e ∈ v) (hew : e ∈ w) : v = w := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  rcases Multiset.mem_cons.mp hw with rfl | hw
  · rfl
  · exact (Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hU) hev
      (mem_total rfl hw hew)).elim

private theorem block_nodup {v : Multiset E} (hTU : T.sum = U) (hU : U.Nodup) (hv : v ∈ T) :
    v.Nodup := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  exact (Multiset.nodup_add.mp hU).1

private theorem blocks_nodup (hTU : T.sum = U) (hU : U.Nodup)
    (hNonempty : ∀ v ∈ T, v ≠ 0) : T.Nodup := by
  subst U
  induction T using Multiset.induction_on with
  | empty => exact Multiset.nodup_zero
  | cons v T ih =>
    rw [Multiset.sum_cons] at hU
    obtain ⟨_, hT, hDisjoint⟩ := Multiset.nodup_add.mp hU
    refine Multiset.nodup_cons.mpr ⟨?_, ih (fun w hw =>
      hNonempty w (Multiset.mem_cons_of_mem hw)) hT⟩
    intro hv
    obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero
      (hNonempty v (Multiset.mem_cons_self _ _))
    exact Multiset.disjoint_left.mp hDisjoint he (mem_total rfl hv he)

variable [DecidableEq E]

private theorem members_card (m : Multiset E) (hm : m.Nodup) : Fintype.card ({e // e ∈ m}) = m.card :=
  Fintype.card_of_subtype (p := fun e => e ∈ m) ⟨m, hm⟩ fun _ => Iff.rfl

private theorem members_prod {A : Type*} [CommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∏ i : {e // e ∈ m}, f i.val) = (m.map f).prod := by
  rw [Finset.prod_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

private theorem members_sum {A : Type*} [AddCommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∑ i : {e // e ∈ m}, f i.val) = (m.map f).sum := by
  rw [Finset.sum_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

set_option maxHeartbeats 1000000 in
private theorem partition_map (hTU : T.sum = U) (hU : U.Nodup) :
    ∃ q : {e // e ∈ U} → {v // v ∈ T},
      (∀ e, e.val ∈ (q e).val) ∧
      (∀ v, #{e | q e = v} = v.val.card) ∧
      ∀ (v : {v // v ∈ T}) (z : E → ℕ),
        (∑ i : {e // q e = v}, z i.val.val) = (v.val.map z).sum := by
  have has (e : {e // e ∈ U}) : ∃ v ∈ T, e.val ∈ v :=
    exists_block (show e.val ∈ T.sum from hTU.symm ▸ e.property)
  let q (e : {e // e ∈ U}) : {v // v ∈ T} := ⟨(has e).choose, (has e).choose_spec.1⟩
  have mem (e : {e // e ∈ U}) : e.val ∈ (q e).val := (has e).choose_spec.2
  have loc (e : {e // e ∈ U}) (v : {v // v ∈ T}) : e.val ∈ v.val ↔ q e = v := by
    constructor
    · intro he
      exact Subtype.ext (eq_block_of_mem hTU hU (q e).property v.property (mem e) he)
    · rintro rfl
      exact mem e
  let iso (v : {v // v ∈ T}) : {e // q e = v} ≃ {e // e ∈ v.val} :=
    { toFun := fun i => ⟨i.val.val, (loc i.val v).mpr i.property⟩
      invFun := fun i =>
        let edge : {e // e ∈ U} := ⟨i.val, mem_total hTU v.property i.property⟩
        ⟨edge, (loc edge v).mp i.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  refine ⟨q, mem, ?_, ?_⟩
  · intro v
    rw [← Fintype.card_subtype (fun e => q e = v)]
    exact (Fintype.card_congr (iso v)).trans (members_card _ (block_nodup hTU hU v.property))
  · intro v z
    rw [← members_sum v.val (block_nodup hTU hU v.property) z]
    exact Fintype.sum_equiv (iso v) _ _ (fun _ => rfl)

end Incidence

set_option maxHeartbeats 1800000 in
/-- The coverage assumption suffices even with repeated enumerator entries. -/
private theorem reduce_network (N : ℕ) (hn : 4 < N)
    (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ) :
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z 2 ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup →
    (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) → margin b N →
    (∀ t ∈ R + S, t.card ≤ 3) →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose 2 : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose 2 : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (2 - f i e) : ℚ)).prod := by
  classical
  intro margin legal hRS hnd _ hcap _ cover
  let Edge := {e // e ∈ R.sum}
  let cap (e : Edge) := b e.val
  let g (i : Ω) (e : Edge) := f i e.val
  obtain ⟨r, _, _, rs⟩ := partition_map (T := R) rfl hnd
  obtain ⟨s, _, _, ss⟩ := partition_map (T := S) hRS.symm hnd
  have hr (v) : (∑ e : {e // r e = v}, cap e.val) = N :=
    (rs v b).trans (hcap _ (Multiset.mem_add.mpr (Or.inl v.property)))
  have hs (v) : (∑ e : {e // s e = v}, cap e.val) = N :=
    (ss v b).trans (hcap _ (Multiset.mem_add.mpr (Or.inr v.property)))
  have full (x : Edge → ℕ) (hx : ∀ v, (∑ e : {e // r e = v}, x e.val) = 2)
      (hy : ∀ v, (∑ e : {e // s e = v}, x e.val) = 2)
      (hz : ∀ e, x e ≤ cap e) : ∃ j, ∀ e, g j e = x e := by
    let z (e : E) := if h : e ∈ R.sum then x ⟨e,h⟩ else 0
    have val (e : Edge) : z e.val = x e := by simp [z, e.property]
    have ok : legal z := by
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases Multiset.mem_add.mp ht with hr' | hs'
        · refine (rs ⟨t,hr'⟩ z).symm.trans (Eq.trans ?_ (hx ⟨t,hr'⟩))
          exact Finset.sum_congr rfl fun i _ => val i.val
        · refine (ss ⟨t,hs'⟩ z).symm.trans (Eq.trans ?_ (hy ⟨t,hs'⟩))
          exact Finset.sum_congr rfl fun i _ => val i.val
      · intro e he
        exact (val ⟨e,he⟩).trans_le (hz ⟨e,he⟩)
    obtain ⟨j,hj⟩ := cover z ok
    exact ⟨j, fun e => (hj e.val e.property).trans (val e)⟩
  have nonempty (t : Multiset E) (ht : t ∈ R + S) : t ≠ 0 := by
    intro h
    have hh := hcap t ht
    change (t.map b).sum = N at hh
    simp only [h, Multiset.map_zero, Multiset.sum_zero] at hh
    omega
  have cardR : Fintype.card {v // v ∈ R} = R.card :=
    members_card R (blocks_nodup rfl hnd fun v hv =>
      nonempty v (Multiset.mem_add.mpr (Or.inl hv)))
  have cardS : Fintype.card {v // v ∈ S} = S.card :=
    members_card S (blocks_nodup hRS.symm hnd fun v hv =>
      nonempty v (Multiset.mem_add.mpr (Or.inr hv)))
  have h := count_bound N (by omega) cap r s hr hs g full
  rw [cardR, cardS] at h
  refine h.trans_eq (sum_congr rfl ?_)
  intro i _
  exact members_prod R.sum hnd (fun e => (N.choose 2 : ℚ) *
    ((b e).choose (f i e) : ℚ) / ((N - b e).choose (2 - f i e) : ℚ))

end

end TwoSelection

private theorem mo_198423_R1_H2_R1_H1 : OMA.R_mo_198423_R1_H2_R1.H1 := by
  intro N hn E Ω _ R S b f margin legal hRS hnd simple hcap hdeg _ cover
  exact TwoSelection.reduce_network N hn E Ω R S b f hRS hnd simple hcap hdeg cover

-- Credit: @mjkang-estrella

/-!
# Three or more selections in a bipartite incidence network

This proves the last hypothesis `H2` (`3 ≤ M`, `2 * M < N`) of the reduction
`mo-198423.R1.H2.R1`. The argument does not use the degree bound, nor the
hypothesis that a row and a column share at most one entry.

## Outline

* A network carries a row array, a column array and one interpolated kernel per
  edge with parameter `t ∈ [0, 1]`. At `t = 1` it is the wanted sum, and at
  `t = 0` it splits into local factors.
* The local vertex arrays come from truncations of `(∑ x)^M`. They have no
  zeros on an open half plane through the origin, by Laguerre polar steps
  and a limit.
* Hence every network is free of zeros when all `|t| < 1`. Far edges
  therefore have an effect that vanishes with their distance (Schwarz lemma).
* Crossing one edge in a double cover does not increase the network sum
  (total positivity of order two and the Cauchy-Binet identity). This yields
  covers with few short closed walks whose normalised sum is no larger.
* Averaging over all covers with a calibrated type gives covers whose
  normalised sum is almost as large as the wanted bound. Together these
  bound the soft network below, and `t → 1` gives the inequality.

## Sources and credit

* Problem: MathOverflow question 198423, and Conjecture 28 of Huang, Kashyap
  and Vontobel (arXiv 2306.02280).
* The idea of comparing finite covers with a calibrated grouped model, and of
  passing through zero free interpolations, was learned from the mathematical
  exposition of the external solution by yukiiqwq245
  (https://github.com/yukiiqwq245/Math, directory Conjecture28). No code from
  that repository is used. The Lean development below is independent.
* The reduction to this step, and the case `M = 1`, are by earlier Left to Solve
  contributors. See `reductions/mo-198423.R1.H2.R1.lean`.
* The incidence section and the conversion from multisets to finite edge types
  are reused from @Qwert-ly's proof of the sibling `mo-198423.R1.H2.R1.H1`,
  which adapts @edjez's proof of `mo-198423.R1.H1` and credits the desk notes
  of @yxchen-leo.
* This step: @mjkang-estrella.
-/

section PartA
open Finset

namespace LiftStep

/-- Half plane with inner normal `u`. -/
def Hp (u : ℂ) : Set ℂ := {z | 0 < (starRingEnd ℂ u * z).re}

/-- Binomially normalised polynomial. -/
def pol (q : ℕ) (p : ℕ → ℂ) (x : ℂ) : ℂ :=
  ∑ i ∈ range (q + 1), (q.choose i : ℂ) * p i * x ^ i

lemma pol_split (q : ℕ) (p : ℕ → ℂ) (x : ℂ) :
    pol (q + 1) p x = pol q p x + x * pol q (fun i => p (i + 1)) x := by
  unfold pol
  rw [sum_range_succ' _ (q+1)]
  have h1 : ∑ i ∈ range (q + 1), ((q+1).choose (i+1) : ℂ) * p (i+1) * x ^ (i+1)
      = ∑ i ∈ range (q + 1), (q.choose (i+1) : ℂ) * p (i+1) * x ^ (i+1)
        + x * ∑ i ∈ range (q + 1), (q.choose i : ℂ) * p (i+1) * x ^ i := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.choose_succ_succ]; push_cast; ring
  rw [h1]
  have h2 : ∑ i ∈ range (q + 1), (q.choose i : ℂ) * p i * x ^ i
      = ∑ i ∈ range (q + 1), (q.choose (i+1) : ℂ) * p (i+1) * x ^ (i+1) + p 0 := by
    have := sum_range_succ' (fun i => (q.choose i : ℂ) * p i * x ^ i) (q+1)
    rw [sum_range_succ] at this
    simp at this
    simpa using this
  rw [h2]; simp; ring

/-- the polynomial as a Mathlib polynomial -/
noncomputable def polP (q : ℕ) (p : ℕ → ℂ) : Polynomial ℂ :=
  ∑ i ∈ range (q + 1), Polynomial.C ((q.choose i : ℂ) * p i) * Polynomial.X ^ i

lemma polP_eval (q p x) : (polP q p).eval x = pol q p x := by
  simp [polP, pol, Polynomial.eval_finset_sum]

lemma polP_natDegree (q p) : (polP q p).natDegree ≤ q := by
  unfold polP
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have := mem_range.mp hi; omega

lemma polP_deriv (q p x) : (polP (q+1) p).derivative.eval x
    = (q+1) * pol q (fun i => p (i+1)) x := by
  unfold polP pol
  rw [Polynomial.derivative_sum, Polynomial.eval_finset_sum, sum_range_succ', mul_sum]
  simp only [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, pow_zero, Polynomial.derivative_one,
    mul_zero, Polynomial.eval_zero, add_zero]
  refine sum_congr rfl fun i _ => ?_
  have h : ((q+1).choose (i+1) : ℂ) * (i+1) = (q+1) * q.choose i := by
    exact_mod_cast (Nat.add_one_mul_choose_eq q i).symm
  simp only [Nat.add_sub_cancel]
  push_cast
  linear_combination (p (i+1) * x^i) * h

/-- Laguerre's polar step. -/
lemma polar_ne {u : ℂ} {q : ℕ} {p : ℕ → ℂ} (h : ∀ x ∈ Hp u, pol (q+1) p x ≠ 0)
    {x z : ℂ} (hx : x ∈ Hp u) (hz : z ∈ Hp u) :
    pol q (fun i => p i + z * p (i+1)) x ≠ 0 := by
  intro h0
  set P := polP (q+1) p with hP
  have hPx : P.eval x ≠ 0 := by rw [hP, polP_eval]; exact h x hx
  have hP0 : P ≠ 0 := by rintro h; simp [h] at hPx
  have e1 : pol q p x + z * pol q (fun i => p (i+1)) x = 0 := by
    rw [← h0]; unfold pol; rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 := pol_split q p x
  have hd := (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hPx
  have hdv : P.derivative.eval x = (q+1) * pol q (fun i => p (i+1)) x := polP_deriv q p x
  have hPv : P.eval x = pol (q+1) p x := polP_eval _ _ _
  -- (x - z) * P' = (q+1) P
  have key : (x - z) * P.derivative.eval x = (q+1) * P.eval x := by
    rw [hdv, hPv, e2]; linear_combination (-(q:ℂ) - 1) * e1
  set W := (P.roots.map fun r => 1 / (x - r)).sum with hW
  have key2 : (x - z) * W = q + 1 := by
    rw [← hd]; field_simp; linear_combination key
  set c := starRingEnd ℂ u with hc
  set d := (c * x).re with hdd
  have hdpos : 0 < d := hx
  have hcard : (Multiset.card P.roots : ℝ) ≤ q + 1 := by
    have := (Polynomial.card_roots' P).trans (polP_natDegree (q+1) p)
    exact_mod_cast this
  -- general inequality
  have gen : ∀ s : Multiset ℂ, (∀ r ∈ s, (c * r).re ≤ 0) →
      d * ‖(s.map fun r => 1 / (x - r)).sum‖^2 ≤
        (Multiset.card s : ℝ) * (c * starRingEnd ℂ ((s.map fun r => 1 / (x - r)).sum)).re := by
    intro s hs
    have t1 : ∀ r ∈ s, d * ‖1 / (x - r)‖^2 ≤ (c * starRingEnd ℂ (1/(x-r))).re := by
      intro r hr
      have h1 : d ≤ (c * (x - r)).re := by
        rw [mul_sub, Complex.sub_re]; have := hs r hr; linarith
      have hne : x - r ≠ 0 := by rintro h; rw [h] at h1; simp at h1; linarith
      have hn : 0 < ‖x-r‖^2 := by positivity
      have e : c * starRingEnd ℂ (1/(x-r)) = (c * (x-r)) * ((1/‖x-r‖^2 : ℝ) : ℂ) := by
        have : (starRingEnd ℂ (x-r)) * (x-r) = ((‖x-r‖^2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : starRingEnd ℂ (x-r) ≠ 0 := (map_ne_zero _).mpr hne
        have h3 : ((‖x-r‖^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        rw [map_div₀, map_one, Complex.ofReal_div, ← this]
        field_simp
        simp
      rw [e, Complex.re_mul_ofReal, norm_div, norm_one, div_pow, one_pow]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    clear hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      have ih := ih fun r hr => t1 r (Multiset.mem_cons_of_mem hr)
      have h1 := t1 r (Multiset.mem_cons_self _ _)
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      set A := 1/(x-r)
      set S := (s.map fun r => 1 / (x - r)).sum
      set m := (Multiset.card s : ℝ)
      have hm : 0 ≤ m := by positivity
      rw [map_add, mul_add, Complex.add_re]
      set a := (c * starRingEnd ℂ A).re
      set b := (c * starRingEnd ℂ S).re
      have hn : ‖A+S‖ ≤ ‖A‖+‖S‖ := norm_add_le _ _
      have hn2 : ‖A+S‖^2 ≤ (‖A‖+‖S‖)^2 := by gcongr
      push_cast
      have hb : 0 ≤ m * b := le_trans (by positivity) ih
      rcases hm.eq_or_lt with h0 | hm
      · have : s = 0 := by
          have : (Multiset.card s : ℝ) = 0 := h0.symm
          exact Multiset.card_eq_zero.mp (by exact_mod_cast this)
        have hS : S = 0 := by simp [S, this]
        have hb0 : b = 0 := by simp [b, hS]
        have hm0 : (Multiset.card s : ℝ) = 0 := h0.symm
        rw [hS, hb0, hm0]; simpa using h1
      · have hb' : d * ‖S‖^2 / m ≤ b := by rw [div_le_iff₀ hm]; linarith
        have : (m+1) * (a+b) ≥ (m+1) * (d*‖A‖^2 + d*‖S‖^2/m) := by gcongr
        have h3 : (m+1) * (d*‖A‖^2 + d*‖S‖^2/m) - d*(‖A‖+‖S‖)^2 = d * (m*‖A‖-‖S‖)^2/m := by
          field_simp; ring
        have h4 : 0 ≤ d * (m*‖A‖-‖S‖)^2/m := by positivity
        nlinarith
  have hroots : ∀ r ∈ P.roots, (c * r).re ≤ 0 := by
    intro r hr
    by_contra hcon
    push Not at hcon
    refine h r hcon ?_
    rw [← polP_eval]; exact (Polynomial.mem_roots hP0).mp hr
  have g := gen P.roots hroots
  rw [← hW] at g
  have hq : (0:ℝ) < q + 1 := by positivity
  have hWne : W ≠ 0 := by
    rintro h; rw [h, mul_zero] at key2
    exact_mod_cast (show ((q:ℂ)+1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero q) key2.symm
  have hWpos : 0 < ‖W‖^2 := by positivity
  have hre : 0 ≤ (c * starRingEnd ℂ W).re := by
    by_contra hcon
    push Not at hcon
    have : (Multiset.card P.roots : ℝ) * (c * starRingEnd ℂ W).re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hcon.le
    have : 0 < d * ‖W‖^2 := by positivity
    linarith
  have g2 : d * ‖W‖^2 ≤ (q+1) * (c * starRingEnd ℂ W).re := g.trans (by gcongr)
  -- (q+1) conj W = (x-z) |W|^2
  have e3 : ((q+1 : ℝ) : ℂ) * (c * starRingEnd ℂ W) = c * (x - z) * ((‖W‖^2 : ℝ) : ℂ) := by
    have : W * starRingEnd ℂ W = ((‖W‖^2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← this]; push_cast; linear_combination (-c * starRingEnd ℂ W) * key2
  have e4 := congrArg Complex.re e3
  rw [Complex.re_ofReal_mul, Complex.re_mul_ofReal] at e4
  rw [e4] at g2
  have : d ≤ (c * (x - z)).re := le_of_mul_le_mul_right g2 hWpos
  rw [mul_sub, Complex.sub_re] at this
  have hz' : 0 < (c * z).re := hz
  linarith

/-! ### One port -/

/-- `α (a+d) + β (b+c)` does not vanish. -/
def Port (α β : ℂ) (X Y : Set ℂ) : Prop :=
  ∀ a b c d : ℂ, (∀ x ∈ X, ∀ y ∈ Y, a + b * x + c * y + d * x * y ≠ 0) →
    α * (a + d) + β * (b + c) ≠ 0

/-- A quadratic without zeros in the open disk. -/
lemma quad_bound {a b c : ℂ} (h : ∀ s : ℂ, ‖s‖ < 1 → a + b * s + c * s^2 ≠ 0) : ‖c‖ ≤ ‖a‖ := by
  by_contra hc
  push Not at hc
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact absurd hc (not_lt.mpr (norm_nonneg _))
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (b^2 - 4*a*c) (n := 2) (by norm_num)
  set r := (-b + w) / (2*c)
  set r' := (-b - w) / (2*c)
  have hr : a + b * r + c * r^2 = 0 := by simp only [r]; field_simp; linear_combination hw
  have hr' : a + b * r' + c * r'^2 = 0 := by simp only [r']; field_simp; linear_combination hw
  have h1 : 1 ≤ ‖r‖ := by by_contra hh; exact h r (not_le.mp hh) hr
  have h2 : 1 ≤ ‖r'‖ := by by_contra hh; exact h r' (not_le.mp hh) hr'
  have : a = c * (r * r') := by simp only [r, r']; field_simp; linear_combination hw
  rw [this, norm_mul, norm_mul] at hc
  have : 1 ≤ ‖r‖ * ‖r'‖ := one_le_mul_of_one_le_of_one_le h1 h2
  nlinarith [norm_nonneg c]

lemma one_add_ne {s : ℂ} (h : ‖s‖ < 1) : 1 + s ≠ 0 := by
  intro h0
  have : s = -1 := by linear_combination h0
  rw [this] at h; simp at h

/-- quadratic trick with centre `p`. -/
lemma port_core {X Y : Set ℂ} {p p' u v : ℂ} (hv : ‖v‖ < ‖u‖)
    (hX : ∀ s : ℂ, ‖s‖ < 1 → (p - p' * s) / (1 + s) ∈ X)
    (hY : ∀ s : ℂ, ‖s‖ < 1 → (starRingEnd ℂ p - starRingEnd ℂ p' * s) / (1 + s) ∈ Y)
    (hp : p * starRingEnd ℂ p = 1) (hp' : p' * starRingEnd ℂ p' = 1)
    (hb : u * p - v * p' = u * starRingEnd ℂ p - v * starRingEnd ℂ p') :
    Port (u + v) (u * p - v * p') X Y := by
  intro a b c d h
  set P := starRingEnd ℂ p
  set P' := starRingEnd ℂ p'
  have hq : ∀ s : ℂ, ‖s‖ < 1 →
      (a + b*p + c*P + d) + (2*a + b*(p - p') + c*(P-P') - d*(p*P'+p'*P)) * s
        + (a - b*p' - c*P' + d) * s^2 ≠ 0 := by
    intro s hs
    have h1 := one_add_ne hs
    have := h _ (hX s hs) _ (hY s hs)
    intro h0
    apply this
    field_simp
    linear_combination h0 + d * hp + d * s^2 * hp'
  have hb1 := quad_bound hq
  have hb0 : a + b*p + c*P + d ≠ 0 := by simpa using hq 0 (by simp)
  have e : (u+v)*(a+d) + (u*p-v*p')*(b+c)
      = u * (a + b*p + c*P + d) + v * (a - b*p' - c*P' + d) := by
    linear_combination c * hb
  rw [e]
  intro h0
  have : ‖u * (a + b*p + c*P + d)‖ = ‖v * (a - b*p' - c*P' + d)‖ := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
  rw [norm_mul, norm_mul] at this
  have h3 : 0 < ‖a + b*p + c*P + d‖ := by positivity
  nlinarith [norm_nonneg v]

/-- Complex noise in the right half plane. -/
lemma port_disk {t : ℂ} (ht : ‖t‖ < 1) : Port ((1+t)/2) ((1-t)/2) (Hp 1) (Hp 1) := by
  have H : ∀ s : ℂ, ‖s‖ < 1 → (1 - 1 * s) / (1 + s) ∈ Hp 1 := by
    intro s hs
    have h1 := one_add_ne hs
    have h2 : 0 < Complex.normSq (1+s) := Complex.normSq_pos.mpr h1
    have h3 : ‖s‖^2 < 1 := by nlinarith [norm_nonneg s]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h3
    change 0 < Complex.re _
    simp only [map_one, one_mul, Complex.div_re]
    rw [← add_div]
    apply div_pos _ h2
    simp; nlinarith
  have := port_core (X := Hp 1) (Y := Hp 1) (p := 1) (p' := 1) (u := 1/2) (v := t/2)
    (by rw [norm_div, norm_div]; simp; linarith)
    H (by simpa using H) (by simp) (by simp) (by simp)
  convert this using 1 <;> ring

/-- Real noise in tilted frames. -/
lemma port_real {α β : ℝ} (hβ : 0 < β) (hαβ : β ≤ α) {u : ℂ} (hu : 0 < u.re) :
    Port α β (Hp u) (Hp (starRingEnd ℂ u)) := by
  -- normalise
  set n := ‖u‖
  have hn : 0 < n := by
    have : u ≠ 0 := by rintro rfl; simp at hu
    positivity
  set C := u.re / n
  set S := u.im / n
  have hCS : C^2 + S^2 = 1 := by
    have : n^2 = u.re^2 + u.im^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [C, S]; field_simp; linarith
  have hC : 0 < C := div_pos hu hn
  have hα : 0 < α := hβ.trans_le hαβ
  set σ := β / α * S
  have hba : β/α ≤ 1 := by rw [div_le_one hα]; exact hαβ
  have hba0 : 0 < β/α := div_pos hβ hα
  have hσ : σ^2 < 1 := by
    have : σ^2 ≤ S^2 := by
      simp only [σ]; rw [mul_pow]
      have : (β/α)^2 ≤ 1 := pow_le_one₀ hba0.le hba
      nlinarith [sq_nonneg S]
    nlinarith [sq_pos_of_pos hC]
  set κ := Real.sqrt (1 - σ^2)
  have hκ : 0 < κ := Real.sqrt_pos.mpr (by linarith)
  have hκ2 : κ^2 = 1 - σ^2 := Real.sq_sqrt (by linarith)
  -- p = e^{i(θ-φ)}, p' = e^{i(θ+φ)}
  set e : ℂ := ⟨C, S⟩
  set w : ℂ := ⟨κ, -σ⟩
  have he : e * starRingEnd ℂ e = 1 := by
    apply Complex.ext <;> simp [e] <;> nlinarith
  have hw : w * starRingEnd ℂ w = 1 := by
    apply Complex.ext <;> simp [w] <;> nlinarith
  have hue : u = n * e := by
    apply Complex.ext <;> simp [e, C, S] <;> field_simp
  have mem : ∀ s : ℂ, ‖s‖ < 1 → 0 < ((w - starRingEnd ℂ w * s) / (1 + s)).re := by
    intro s hs
    have h1 := one_add_ne hs
    have h2 : 0 < Complex.normSq (1+s) := Complex.normSq_pos.mpr h1
    have h3 : ‖s‖^2 < 1 := by nlinarith [norm_nonneg s]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h3
    rw [Complex.div_re, ← add_div]
    apply div_pos _ h2
    simp [w]
    nlinarith [mul_pos hκ (sub_pos.mpr h3)]
  have mem' : ∀ s : ℂ, ‖s‖ < 1 → 0 < ((starRingEnd ℂ w - w * s) / (1 + s)).re := by
    intro s hs
    have h1 := one_add_ne hs
    have h2 : 0 < Complex.normSq (1+s) := Complex.normSq_pos.mpr h1
    have h3 : ‖s‖^2 < 1 := by nlinarith [norm_nonneg s]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h3
    rw [Complex.div_re, ← add_div]
    apply div_pos _ h2
    simp [w]
    nlinarith [mul_pos hκ (sub_pos.mpr h3)]
  set A : ℝ := (α + β * C / κ) / 2
  set B : ℝ := (α - β * C / κ) / 2
  have hcore := port_core (X := Hp u) (Y := Hp (starRingEnd ℂ u)) (p := e * w)
    (p' := e * starRingEnd ℂ w) (u := (A:ℂ)) (v := (B:ℂ)) ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 : (A:ℂ) + B = α := by
      rw [← Complex.ofReal_add]; congr 1; simp only [A, B]; ring
    have h2 : (A:ℂ) * (e*w) - B * (e * starRingEnd ℂ w) = β := by
      have hs : α * σ = β * S := by simp only [σ]; field_simp
      have hAB : A - B = β * C / κ := by simp only [A, B]; ring
      have hAB' : A + B = α := by simp only [A, B]; ring
      have hAB2 : (A - B) * κ = β * C := by rw [hAB]; field_simp
      apply Complex.ext
      · simp [e, w]; linear_combination C * hAB2 + S * hs + S * σ * hAB' + β * hCS
      · simp [e, w]; linear_combination S * hAB2 - C * hs - C * σ * hAB'
    rwa [h1, h2] at hcore
  · have hp : 0 < β * C / κ := by positivity
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have : 0 < A := by simp only [A]; positivity
    rw [abs_of_pos this, abs_lt]; constructor <;> simp only [A, B] <;> linarith
  · intro s hs
    change 0 < Complex.re _
    have : starRingEnd ℂ u * ((e*w - e*starRingEnd ℂ w * s)/(1+s))
        = (n:ℂ) * ((w - starRingEnd ℂ w * s)/(1+s)) := by
      rw [hue, map_mul, Complex.conj_ofReal]
      linear_combination (n * ((w - starRingEnd ℂ w * s)/(1+s))) * he
    rw [this, Complex.re_ofReal_mul]; exact mul_pos hn (mem s hs)
  · intro s hs
    change 0 < Complex.re _
    have : starRingEnd ℂ (starRingEnd ℂ u) * ((starRingEnd ℂ (e*w)
          - starRingEnd ℂ (e*starRingEnd ℂ w) * s)/(1+s))
        = (n:ℂ) * ((starRingEnd ℂ w - w * s)/(1+s)) := by
      rw [Complex.conj_conj, map_mul, map_mul, Complex.conj_conj]
      nth_rewrite 1 [hue]
      linear_combination (n * ((starRingEnd ℂ w - w * s)/(1+s))) * he
    rw [this, Complex.re_ofReal_mul]; exact mul_pos hn (mem' s hs)
  · rw [map_mul]; linear_combination (w * starRingEnd ℂ w) * he + hw
  · rw [map_mul, Complex.conj_conj]; linear_combination (w * starRingEnd ℂ w) * he + hw
  · have hs : α * σ = β * S := by simp only [σ]; field_simp
    have hAB : A - B = β * C / κ := by simp only [A, B]; ring
    have hAB' : A + B = α := by simp only [A, B]; ring
    have hAB2 : (A - B) * κ = β * C := by rw [hAB]; field_simp
    apply Complex.ext
    · simp [e, w]
    · simp [e, w]; linear_combination 2 * S * hAB2 - 2 * C * hs - 2 * C * σ * hAB'

end LiftStep

end PartA

section PartB
open Finset

namespace LiftStep

lemma pol_add (q p p' x) : pol q (fun i => p i + p' i) x = pol q p x + pol q p' x := by
  unfold pol; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

lemma pol_smul (q c p x) : pol q (fun i => c * p i) x = c * pol q p x := by
  unfold pol; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- two variable version -/
def bi (m n : ℕ) (p : ℕ → ℕ → ℂ) (x y : ℂ) : ℂ := pol m (fun i => pol n (p i) y) x

lemma bi_swap (m n p x y) : bi m n p x y = bi n m (fun j i => p i j) y x := by
  unfold bi pol
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma bi_add (m n p p' x y) : bi m n (fun i j => p i j + p' i j) x y = bi m n p x y + bi m n p' x y := by
  unfold bi; simp only [pol_add]

lemma bi_smul (m n c p x y) : bi m n (fun i j => c * p i j) x y = c * bi m n p x y := by
  unfold bi; simp only [pol_smul]

lemma bi_polar_left {u v : ℂ} {m n p} (h : ∀ x ∈ Hp u, ∀ y ∈ Hp v, bi (m+1) n p x y ≠ 0)
    {z : ℂ} (hz : z ∈ Hp u) : ∀ x ∈ Hp u, ∀ y ∈ Hp v,
      bi m n (fun i j => p i j + z * p (i+1) j) x y ≠ 0 := by
  intro x hx y hy
  have := polar_ne (p := fun i => pol n (p i) y) (fun x hx => h x hx y hy) hx hz
  unfold bi; simpa only [pol_add, pol_smul] using this

lemma bi_polar_right {u v : ℂ} {m n p} (h : ∀ x ∈ Hp u, ∀ y ∈ Hp v, bi m (n+1) p x y ≠ 0)
    {z : ℂ} (hz : z ∈ Hp v) : ∀ x ∈ Hp u, ∀ y ∈ Hp v,
      bi m n (fun i j => p i j + z * p i (j+1)) x y ≠ 0 := by
  intro x hx y hy
  rw [bi_swap]
  exact bi_polar_left (p := fun j i => p i j) (fun y hy x hx => by
    rw [bi_swap]; exact h x hx y hy) hz y hy x hx

/-! ### Edge kernel -/
section ker
variable {A : Type*} [CommRing A]

/-- coefficient of `u^k v^l` in `(a (1+uv) + b (u+v))^q`. -/
def ker (a b : A) : ℕ → ℕ → ℕ → A
  | 0, k, l => if k = 0 ∧ l = 0 then 1 else 0
  | q+1, k, l => a * (ker a b q k l + if 1 ≤ k ∧ 1 ≤ l then ker a b q (k-1) (l-1) else 0)
      + b * ((if 1 ≤ k then ker a b q (k-1) l else 0) + if 1 ≤ l then ker a b q k (l-1) else 0)

lemma ker_zero_of_lt (a b : A) : ∀ q k l, (q < k ∨ q < l) → ker a b q k l = 0
  | 0, k, l, h => by simp [ker]; omega
  | q+1, k, l, h => by
    have ih := ker_zero_of_lt a b q
    rw [ker, ih k l (by omega)]
    split_ifs <;> (try rw [ih (k-1) (l-1) (by omega)]) <;> (try rw [ih (k-1) l (by omega)]) <;>
      (try rw [ih k (l-1) (by omega)]) <;> simp

/-- the kernel as a functional -/
def Kf (a b : A) (q : ℕ) (p : ℕ → ℕ → A) : A :=
  ∑ k ∈ range (q+1), ∑ l ∈ range (q+1), ker a b q k l * p k l

lemma Kf_succ (a b : A) (q p) : Kf a b (q+1) p =
    Kf a b q (fun k l => a * (p k l + p (k+1) (l+1)) + b * (p (k+1) l + p k (l+1))) := by
  have e1 : ∀ g : ℕ → ℕ → A, (∀ k l, (q < k ∨ q < l) → g k l = 0) → ∀ p : ℕ → ℕ → A,
      ∑ k ∈ range (q+2), ∑ l ∈ range (q+2), g k l * p k l
        = ∑ k ∈ range (q+1), ∑ l ∈ range (q+1), g k l * p k l := by
    intro g hg p
    rw [sum_range_succ]
    have : ∑ l ∈ range (q+2), g (q+1) l * p (q+1) l = 0 :=
      sum_eq_zero fun l _ => by rw [hg _ _ (Or.inl (by omega)), zero_mul]
    rw [this, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_range_succ, hg k (q+1) (Or.inr (by omega)), zero_mul, add_zero]
  have hz := ker_zero_of_lt a b q
  set g := ker a b q
  have hs1 : ∀ k l, (q < k ∨ q < l) → g k l = 0 := hz
  have shift : ∀ f : ℕ → A, ∀ p : ℕ → A, (∀ k, q < k → f k = 0) →
      ∑ k ∈ range (q+2), (if 1 ≤ k then f (k-1) else 0) * p k
        = ∑ k ∈ range (q+1), f k * p (k+1) := by
    intro f p _
    rw [sum_range_succ']; simp
  have cut : ∀ f : ℕ → A, ∀ p : ℕ → A, (∀ k, q < k → f k = 0) →
      ∑ k ∈ range (q+2), f k * p k = ∑ k ∈ range (q+1), f k * p k := by
    intro f p h; rw [sum_range_succ, h _ (by omega)]; simp
  have t1 := e1 g hs1 p
  have t2 : ∑ k ∈ range (q+2), ∑ l ∈ range (q+2),
      (if 1 ≤ k ∧ 1 ≤ l then g (k-1) (l-1) else 0) * p k l
      = ∑ k ∈ range (q+1), ∑ l ∈ range (q+1), g k l * p (k+1) (l+1) := by
    rw [sum_range_succ']
    have : ∑ l ∈ range (q+2), (if 1 ≤ 0 ∧ 1 ≤ l then g (0-1) (l-1) else 0) * p 0 l = 0 :=
      sum_eq_zero fun l _ => by simp
    rw [this, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_range_succ']; simp
  have t3 : ∑ k ∈ range (q+2), ∑ l ∈ range (q+2),
      (if 1 ≤ k then g (k-1) l else 0) * p k l
      = ∑ k ∈ range (q+1), ∑ l ∈ range (q+1), g k l * p (k+1) l := by
    rw [sum_range_succ']
    simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, zero_mul, sum_const_zero, add_zero]
    refine sum_congr rfl fun k _ => ?_
    simpa using cut (g k) (p (k+1)) fun l h => hs1 k l (Or.inr h)
  have t4 : ∑ k ∈ range (q+2), ∑ l ∈ range (q+2),
      (if 1 ≤ l then g k (l-1) else 0) * p k l
      = ∑ k ∈ range (q+1), ∑ l ∈ range (q+1), g k l * p k (l+1) := by
    have : ∀ k ∈ range (q+2), ∑ l ∈ range (q+2), (if 1 ≤ l then g k (l-1) else 0) * p k l
        = ∑ l ∈ range (q+1), g k l * p k (l+1) := fun k _ =>
      shift (g k) (p k) fun l h => hs1 k l (Or.inr h)
    rw [sum_congr rfl this, sum_range_succ]
    have : ∑ l ∈ range (q+1), g (q+1) l * p (q+1) (l+1) = 0 :=
      sum_eq_zero fun l _ => by rw [hs1 _ _ (Or.inl (by omega)), zero_mul]
    rw [this, add_zero]
  calc Kf a b (q+1) p
      = a * (∑ k ∈ range (q+2), ∑ l ∈ range (q+2), g k l * p k l
          + ∑ k ∈ range (q+2), ∑ l ∈ range (q+2),
            (if 1 ≤ k ∧ 1 ≤ l then g (k-1) (l-1) else 0) * p k l)
        + b * (∑ k ∈ range (q+2), ∑ l ∈ range (q+2), (if 1 ≤ k then g (k-1) l else 0) * p k l
          + ∑ k ∈ range (q+2), ∑ l ∈ range (q+2), (if 1 ≤ l then g k (l-1) else 0) * p k l) := by
        unfold Kf
        simp only [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
        rw [ker]; ring
    _ = _ := by
        rw [t1, t2, t3, t4]; unfold Kf
        simp only [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

lemma Kf_zero (a b : A) (p) : Kf a b 0 p = p 0 0 := by simp [Kf, ker]

lemma map_ker {B : Type*} [CommRing B] (φ : A →+* B) (a b : A) :
    ∀ q k l, φ (ker a b q k l) = ker (φ a) (φ b) q k l
  | 0, k, l => by simp only [ker]; split_ifs <;> simp
  | q+1, k, l => by
    simp only [ker, map_add, map_mul, ← map_ker φ a b q]
    split_ifs <;> simp

end ker

lemma Hp_nonempty {u : ℂ} (hu : u ≠ 0) : (Hp u).Nonempty := by
  refine ⟨u, ?_⟩
  change 0 < Complex.re _
  rw [mul_comm, Complex.mul_conj]; simpa using Complex.normSq_pos.mpr hu

/-- Contracting one edge preserves non vanishing. -/
lemma edge_ne {α β u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hp : Port α β (Hp u) (Hp v)) :
    ∀ (q : ℕ) (p : ℕ → ℕ → ℂ), (∀ x ∈ Hp u, ∀ y ∈ Hp v, bi q q p x y ≠ 0) → Kf α β q p ≠ 0
  | 0, p, h => by
    obtain ⟨x, hx⟩ := Hp_nonempty hu
    obtain ⟨y, hy⟩ := Hp_nonempty hv
    have := h x hx y hy
    rw [Kf_zero]; simpa [bi, pol] using this
  | q+1, p, h => by
    rw [Kf_succ]
    refine edge_ne hu hv hp q _ fun x hx y hy => ?_
    have h2 := hp (bi q q p x y) (bi q q (fun i j => p (i+1) j) x y)
      (bi q q (fun i j => p i (j+1)) x y) (bi q q (fun i j => p (i+1) (j+1)) x y) (by
        intro z hz w hw
        have := bi_polar_right (bi_polar_left h hz) hw x hx y hy
        intro h0
        apply this
        rw [← h0]
        simp only [mul_add, ← mul_assoc, bi_add, bi_smul, ← add_assoc]
        ring)
    simp only [bi_add, bi_smul]
    exact h2

/-! ### Minors -/

lemma pos_mem_Hp {u : ℂ} (hu : 0 < u.re) {e : ℝ} (he : 0 < e) : (e : ℂ) ∈ Hp u := by
  change 0 < Complex.re _
  rw [Complex.re_mul_ofReal]; simpa using mul_pos hu he

/-- real arrays nonvanishing in all frames -/
def Fr (m n : ℕ) (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ u : ℂ, 0 < u.re → ∀ x ∈ Hp u, ∀ y ∈ Hp (starRingEnd ℂ u),
    bi m n (fun i j => (p i j : ℂ)) x y ≠ 0

lemma Fr.swap {m n p} (h : Fr m n p) : Fr n m (fun j i => p i j) := by
  intro u hu y hy x hx
  rw [bi_swap]
  exact h (starRingEnd ℂ u) (by simpa) x hx y (by simpa using hy)

lemma Fr.left {m n p} (h : Fr (m+1) n p) {e : ℝ} (he : 0 < e) :
    Fr m n (fun i j => p i j + e * p (i+1) j) := by
  intro u hu x hx y hy
  have := bi_polar_left (h u hu) (pos_mem_Hp hu he) x hx y hy
  simpa using this

lemma Fr.smul {m n p} (h : Fr m n p) {c : ℝ} (hc : c ≠ 0) : Fr m n (fun i j => c * p i j) := by
  intro u hu x hx y hy
  push_cast
  rw [bi_smul]
  exact mul_ne_zero (by exact_mod_cast hc) (h u hu x hx y hy)

lemma Fr.left' {m n p} (h : Fr (m+1) n p) {e : ℝ} (he : 0 < e) :
    Fr m n (fun i j => p (i+1) j + e * p i j) := by
  have := (h.left (inv_pos.mpr he)).smul he.ne'
  convert this using 3
  field_simp; ring

lemma minor_base {p} (h : Fr 1 1 p) : p 1 0 * p 0 1 ≤ p 0 0 * p 1 1 := by
  by_contra hc
  push Not at hc
  set a := p 0 0
  set b := p 1 0
  set c := p 0 1
  set d := p 1 1
  have hcd : 0 < c^2 + d^2 := by
    by_contra h0
    have h1 : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have h2 : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    simp [h1, h2] at hc
  have hne : (c:ℂ) + d * Complex.I ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp at h1 h2
    simp [h1, h2] at hcd
  set y : ℂ := -(a + b * Complex.I) / (c + d * Complex.I)
  have hyim : y.im < 0 := by
    have : y.im = (a*d - b*c)/(c^2+d^2) := by
      simp only [y, Complex.div_im, Complex.normSq_apply]
      simp; field_simp; ring
    rw [this]; exact div_neg_of_neg_of_pos (by linarith) hcd
  -- choose frame
  obtain ⟨e, he, hey⟩ : ∃ e : ℝ, 0 < e ∧ 0 < e * y.re - y.im := by
    refine ⟨-y.im / (2*(|y.re|+1)), by have := abs_nonneg y.re; apply div_pos <;> linarith, ?_⟩
    have h1 : 0 < 2*(|y.re|+1) := by have := abs_nonneg y.re; linarith
    have h2 : -|y.re| ≤ y.re := neg_abs_le _
    have : -y.im / (2*(|y.re|+1)) * y.re - y.im = -y.im * (2*(|y.re|+1) + y.re)/(2*(|y.re|+1)) := by
      field_simp; ring
    rw [this]
    apply div_pos (mul_pos (by linarith) (by have := abs_nonneg y.re; linarith)) h1
  refine h ⟨e, 1⟩ he Complex.I ?_ y ?_ ?_
  · change 0 < Complex.re _; simp
  · change 0 < Complex.re _; simpa using hey
  · simp only [bi, pol, sum_range_succ, range_zero, sum_empty]
    have : y * (c + d * Complex.I) = -(a + b * Complex.I) := div_mul_cancel₀ _ hne
    simp
    change (a:ℂ) + c * y + (b + d*y) * Complex.I = 0
    linear_combination this

/-- limit in a quadratic -/
lemma lim_nonneg {A B C : ℝ} (h : ∀ e : ℝ, 0 < e → 0 ≤ A + B * e + C * e^2) : 0 ≤ A := by
  have h1 : Filter.Tendsto (fun e : ℝ => A + B * e + C * e^2) (nhdsWithin 0 (Set.Ioi 0)) (nhds A) := by
    have : Continuous (fun e : ℝ => A + B * e + C * e^2) := by fun_prop
    have := this.tendsto 0
    simp at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with e he using h e he

lemma minor_left : ∀ (m : ℕ) (p : ℕ → ℕ → ℝ), Fr (m+1) 1 p → ∀ i ≤ m,
    p (i+1) 0 * p i 1 ≤ p i 0 * p (i+1) 1
  | 0, p, h, i, hi => by obtain rfl : i = 0 := by omega
                         exact minor_base h
  | m+1, p, h, i, hi => by
    rcases Nat.lt_or_ge i (m+1) with h1 | h1
    · have : ∀ e : ℝ, 0 < e → _ := fun e he => sub_nonneg.mpr
        (minor_left m _ (h.left he) i (by omega))
      refine sub_nonneg.mp (lim_nonneg (A := p i 0 * p (i+1) 1 - p (i+1) 0 * p i 1)
        (B := p i 0 * p (i+2) 1 + p (i+1) 0 * p (i+1) 1 - p (i+2) 0 * p i 1 - p (i+1) 0 * p (i+1) 1)
        (C := p (i+1) 0 * p (i+2) 1 - p (i+2) 0 * p (i+1) 1) fun e he => ?_)
      have := this e he
      simp only [add_assoc, Nat.reduceAdd] at this ⊢
      linarith
    · obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
      have : ∀ e : ℝ, 0 < e → _ := fun e he => sub_nonneg.mpr
        (minor_left m _ (h.left' he) j (by omega))
      refine sub_nonneg.mp (lim_nonneg (A := p (j+1) 0 * p (j+2) 1 - p (j+2) 0 * p (j+1) 1)
        (B := p (j+1) 0 * p (j+1) 1 + p j 0 * p (j+2) 1 - p (j+2) 0 * p j 1 - p (j+1) 0 * p (j+1) 1)
        (C := p j 0 * p (j+1) 1 - p (j+1) 0 * p j 1) fun e he => ?_)
      have := this e he
      simp only [add_assoc, Nat.reduceAdd] at this ⊢
      linarith

lemma minor_adj : ∀ (n m : ℕ) (p : ℕ → ℕ → ℝ), Fr (m+1) (n+1) p → ∀ i ≤ m, ∀ j ≤ n,
    p (i+1) j * p i (j+1) ≤ p i j * p (i+1) (j+1)
  | 0, m, p, h, i, hi, j, hj => by obtain rfl : j = 0 := by omega
                                   exact minor_left m p h i hi
  | n+1, m, p, h, i, hi, j, hj => by
    rcases Nat.lt_or_ge j (n+1) with h1 | h1
    · have : ∀ e : ℝ, 0 < e → _ := fun e he => sub_nonneg.mpr
        (minor_adj n m _ (h.swap.left he).swap i hi j (by omega))
      refine sub_nonneg.mp (lim_nonneg (A := p i j * p (i+1) (j+1) - p (i+1) j * p i (j+1))
        (B := p i j * p (i+1) (j+2) + p i (j+1) * p (i+1) (j+1) - p (i+1) j * p i (j+2)
          - p (i+1) (j+1) * p i (j+1))
        (C := p i (j+1) * p (i+1) (j+2) - p (i+1) (j+1) * p i (j+2)) fun e he => ?_)
      have := this e he
      simp only [add_assoc, Nat.reduceAdd] at this ⊢
      linarith
    · obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
      have : ∀ e : ℝ, 0 < e → _ := fun e he => sub_nonneg.mpr
        (minor_adj n m _ (h.swap.left' he).swap i hi k (by omega))
      refine sub_nonneg.mp (lim_nonneg
        (A := p i (k+1) * p (i+1) (k+2) - p (i+1) (k+1) * p i (k+2))
        (B := p i (k+1) * p (i+1) (k+1) + p i k * p (i+1) (k+2) - p (i+1) (k+1) * p i (k+1)
          - p (i+1) k * p i (k+2))
        (C := p i k * p (i+1) (k+1) - p (i+1) k * p i (k+1)) fun e he => ?_)
      have := this e he
      simp only [add_assoc, Nat.reduceAdd] at this ⊢
      linarith

/-- total positivity of order two on `[0,q]²` -/
def TP2 (q : ℕ) (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ i i' j j', i ≤ i' → i' ≤ q → j ≤ j' → j' ≤ q → p i' j * p i j' ≤ p i j * p i' j'

lemma tp2_of_adj {q : ℕ} {p : ℕ → ℕ → ℝ} (hpos : ∀ i ≤ q, ∀ j ≤ q, 0 < p i j)
    (h : ∀ i j, i + 1 ≤ q → j + 1 ≤ q → p (i+1) j * p i (j+1) ≤ p i j * p (i+1) (j+1)) :
    TP2 q p := by
  have h1 : ∀ i j j', i + 1 ≤ q → j ≤ j' → j' ≤ q → p (i+1) j * p i j' ≤ p i j * p (i+1) j' := by
    intro i j j' hi hj
    induction j', hj using Nat.le_induction with
    | base => intro _; rw [mul_comm]
    | succ k hk ih =>
      intro hq
      have a1 := ih (by omega)
      have a2 := h i k hi hq
      have p1 := hpos i (by omega) k (by omega)
      have p2 := hpos (i+1) (by omega) k (by omega)
      have p3 := hpos i (by omega) (k+1) (by omega)
      have p4 := hpos (i+1) (by omega) (k+1) (by omega)
      have p5 := hpos i (by omega) j (by omega)
      have p6 := hpos (i+1) (by omega) j (by omega)
      have : (p (i+1) j * p i (k+1)) * (p i k * p (i+1) k) ≤ (p i j * p (i+1) (k+1)) * (p i k * p (i+1) k) := by
        calc _ = (p (i+1) j * p i k) * (p (i+1) k * p i (k+1)) := by ring
          _ ≤ (p i j * p (i+1) k) * (p i k * p (i+1) (k+1)) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right this (by positivity)
  intro i i' j j' hi hi' hj hj'
  induction i', hi using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have a1 := ih (by omega)
    have a2 := h1 k j j' hi' hj hj'
    have p1 := hpos k (by omega) j (by omega)
    have p2 := hpos k (by omega) j' (by omega)
    have p3 := hpos i (by omega) j (by omega)
    have p4 := hpos i (by omega) j' (by omega)
    have p5 := hpos (k+1) (by omega) j (by omega)
    have p6 := hpos (k+1) (by omega) j' (by omega)
    have : (p (k+1) j * p i j') * (p k j * p k j') ≤ (p i j * p (k+1) j') * (p k j * p k j') := by
      calc _ = (p k j * p i j') * (p (k+1) j * p k j') := by ring
        _ ≤ (p i j * p k j') * (p k j * p (k+1) j') := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right this (by positivity)

lemma Fr.tp2 {q : ℕ} {p : ℕ → ℕ → ℝ} (hpos : ∀ i ≤ q, ∀ j ≤ q, 0 < p i j) (h : Fr q q p) :
    TP2 q p := by
  refine tp2_of_adj hpos fun i j hi hj => ?_
  obtain ⟨m, rfl⟩ : ∃ m, q = m+1 := ⟨q-1, by omega⟩
  exact minor_adj m m p h i (by omega) j (by omega)

/-! ### The kernel itself -/

lemma ker_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∀ q k l, k ≤ q → l ≤ q → 0 < ker a b q k l := by
  have nn : ∀ q k l, 0 ≤ ker a b q k l := by
    intro q
    induction q with
    | zero => intro k l; simp only [ker]; split_ifs <;> norm_num
    | succ q ih =>
      intro k l; simp only [ker]
      have := ih k l; have := ih (k-1) (l-1); have := ih (k-1) l; have := ih k (l-1)
      split_ifs <;> positivity
  intro q
  induction q with
  | zero =>
    intro k l hk hl
    obtain rfl : k = 0 := by omega
    obtain rfl : l = 0 := by omega
    simp [ker]
  | succ q ih =>
    intro k l hk hl
    simp only [ker]
    have n1 := nn q k l; have n2 := nn q (k-1) (l-1); have n3 := nn q (k-1) l; have n4 := nn q k (l-1)
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · rcases Nat.eq_zero_or_pos l with rfl | hl'
      · have := ih 0 0 (by omega) (by omega); simp; positivity
      · have := ih 0 (l-1) (by omega) (by omega)
        have h : 1 ≤ l := hl'
        simp [h]; positivity
    · have h : 1 ≤ k := hk'
      rcases Nat.eq_zero_or_pos l with rfl | hl'
      · have := ih (k-1) 0 (by omega) (by omega)
        simp [h]; positivity
      · have h2 : 1 ≤ l := hl'
        have := ih (k-1) (l-1) (by omega) (by omega)
        simp [h, h2]; positivity

lemma ker_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∀ q k l, 0 ≤ ker a b q k l := by
  intro q
  induction q with
  | zero => intro k l; simp only [ker]; split_ifs <;> norm_num
  | succ q ih =>
    intro k l; simp only [ker]
    have := ih k l; have := ih (k-1) (l-1); have := ih (k-1) l; have := ih k (l-1)
    split_ifs <;> positivity

lemma Kf_geom {A : Type*} [CommRing A] (a b x y : A) : ∀ (q : ℕ) (c : A),
    Kf a b q (fun k l => c * (x^k * y^l)) = c * (a * (1 + x*y) + b * (x + y))^q
  | 0, c => by simp [Kf_zero]
  | q+1, c => by
    rw [Kf_succ, pow_succ' _ q, ← mul_assoc, ← Kf_geom a b x y q]
    congr 1; funext k l; ring

/-- the normalised kernel is nonvanishing in every frame -/
lemma ker_frame {a b : ℝ} (hb : 0 < b) (hab : b < a) {u x y : ℂ} (hu : 0 < u.re)
    (hx : x ∈ Hp u) (hy : y ∈ Hp (starRingEnd ℂ u)) :
    (a:ℂ) * (1 + x*y) + b * (x + y) ≠ 0 := by
  intro h0
  have hx' : 0 < u.re * x.re + u.im * x.im := by
    have : 0 < Complex.re _ := hx; simpa using this
  have hy' : 0 < u.re * y.re - u.im * y.im := by
    have : 0 < Complex.re _ := hy; simpa using this
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp at h1 h2
  have ha : 0 < a := hb.trans hab
  -- Re( u y |b + a x|^2 )
  set X := x.re; set Y := x.im; set P := y.re; set Q := y.im; set C := u.re; set S := u.im
  have hD : 0 ≤ (b + a*X)^2 + (a*Y)^2 := by positivity
  have key : (C*P - S*Q) * ((b + a*X)^2 + (a*Y)^2)
      = -((a^2-b^2) * (C*X+S*Y) + C * (a*b*(1+X^2+Y^2) + 2*b^2*X)) := by
    linear_combination (C*(b+a*X) + S*(a*Y)) * h1 + (C*(a*Y) - S*(b+a*X)) * h2
  have h3 : 0 ≤ (C*P - S*Q) * ((b + a*X)^2 + (a*Y)^2) := by positivity
  have h4 : 0 < (a^2-b^2) * (C*X+S*Y) := mul_pos (by nlinarith) hx'
  have h5 : 0 ≤ a*b*(1+X^2+Y^2) + 2*b^2*X := by
    have e1 : 0 ≤ a*b*(1+X)^2 := by positivity
    have e2 : 0 ≤ a*b*(1-X)^2 := by positivity
    have e3 : 0 ≤ a*b*Y^2 := by positivity
    rcases le_total 0 X with h | h
    · nlinarith [mul_nonneg (mul_pos hb hb).le h, mul_nonneg (mul_pos ha hb).le h]
    · nlinarith [mul_nonneg (mul_pos hb (sub_pos.mpr hab)).le (neg_nonneg.mpr h)]
  have h6 : 0 ≤ C * (a*b*(1+X^2+Y^2) + 2*b^2*X) := mul_nonneg hu.le h5
  linarith

/-- The noise kernel is totally positive of order two. -/
lemma ker_tp2 {a b : ℝ} (hb : 0 < b) (hab : b < a) (q : ℕ) : TP2 q (ker a b q) := by
  set p : ℕ → ℕ → ℝ := fun k l => ker a b q k l / (q.choose k * q.choose l)
  have cp : ∀ k ≤ q, (0:ℝ) < q.choose k := fun k hk => by exact_mod_cast Nat.choose_pos hk
  have hfr : Fr q q p := by
    intro u hu x hx y hy
    have : bi q q (fun i j => (p i j : ℂ)) x y = Kf (a:ℂ) b q (fun k l => 1 * (x^k*y^l)) := by
      unfold bi pol Kf
      refine sum_congr rfl fun k hk => ?_
      rw [mul_assoc, mul_comm, mul_assoc, sum_mul]
      refine sum_congr rfl fun l hl => ?_
      have h1 : (q.choose k : ℂ) ≠ 0 := by
        exact_mod_cast (cp k (by have := mem_range.mp hk; omega)).ne'
      have h2 : (q.choose l : ℂ) ≠ 0 := by
        exact_mod_cast (cp l (by have := mem_range.mp hl; omega)).ne'
      have h3 : ((ker a b q k l : ℝ) : ℂ) = ker (a:ℂ) b q k l :=
        map_ker Complex.ofRealHom a b q k l
      simp only [p]; push_cast; rw [h3]; field_simp
    rw [this, Kf_geom, one_mul]
    exact pow_ne_zero _ (ker_frame hb hab hu hx hy)
  have hp : ∀ i ≤ q, ∀ j ≤ q, 0 < p i j := fun i hi j hj =>
    div_pos (ker_pos (hb.trans hab) hb q i j hi hj) (mul_pos (cp i hi) (cp j hj))
  intro i i' j j' hi hi' hj hj'
  have h := hfr.tp2 hp i i' j j' hi hi' hj hj'
  have c1 := cp i (hi.trans hi'); have c2 := cp i' hi'
  have c3 := cp j (hj.trans hj'); have c4 := cp j' hj'
  simp only [p] at h
  rw [div_mul_div_comm, div_mul_div_comm] at h
  have e : (q.choose i' * q.choose j * (q.choose i * q.choose j') : ℝ)
    = q.choose i * q.choose j * (q.choose i' * q.choose j') := by ring
  rw [e] at h
  exact (div_le_div_iff_of_pos_right (by positivity)).mp h

/-- the diagonal lower bound -/
lemma ker_diag {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∀ q k, a^q * q.choose k ≤ ker a b q k k := by
  intro q
  induction q with
  | zero => intro k; cases k <;> simp [ker]
  | succ q ih =>
    intro k
    simp only [ker]
    have n3 := ker_nonneg ha hb q (k-1) k; have n4 := ker_nonneg ha hb q k (k-1)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have := ih 0; simp at this ⊢; rw [pow_succ']; gcongr
    · obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      have h1 := ih (j+1); have h2 := ih j
      simp at n3 n4 ⊢
      rw [Nat.choose_succ_succ, pow_succ']; push_cast
      calc _ = a * (a^q * q.choose (j+1) + a^q * q.choose j) := by ring
        _ ≤ a * (ker a b q (j+1) (j+1) + ker a b q j j) := by gcongr
        _ ≤ _ := by have : 0 ≤ b * (ker a b q j (j+1) + ker a b q (j+1) j) := by positivity
                    linarith

lemma ker_one {A : Type*} [CommRing A] : ∀ q k l, ker (1:A) 0 q k l = if k = l then (q.choose k : A) else 0 := by
  intro q
  induction q with
  | zero => intro k l; cases k <;> cases l <;> simp [ker]
  | succ q ih =>
    intro k l
    simp only [ker, ih]
    rcases k with _ | k <;> rcases l with _ | l <;> simp [Nat.choose_succ_succ]
    split_ifs <;> simp [add_comm]

lemma ker_half {A : Type*} [CommRing A] (h : A) : ∀ q k l,
    ker h h q k l = h^q * (q.choose k * q.choose l) := by
  intro q
  induction q with
  | zero => intro k l; cases k <;> cases l <;> simp [ker]
  | succ q ih =>
    intro k l
    simp only [ker, ih]
    rcases k with _ | k <;> rcases l with _ | l <;> simp [Nat.choose_succ_succ] <;> ring

end LiftStep

end PartB

section PartC
open Finset

namespace LiftStep

section Part
variable {F : Type} [Fintype F] [DecidableEq F]

/-- labels -/
def box (q : F → ℕ) : Finset (F → ℕ) := Fintype.piFinset fun f => range (q f + 1)

lemma mem_box {q : F → ℕ} {k : F → ℕ} : k ∈ box q ↔ ∀ f, k f ≤ q f := by
  simp [box, Fintype.mem_piFinset, Nat.lt_succ_iff]

lemma sum4 {M I J K L : Type*} [AddCommMonoid M] (a : Finset I) (b : Finset J) (c : Finset K)
    (d : Finset L) (f : I → J → K → L → M) :
    ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ c, ∑ l ∈ d, f i j k l = ∑ k ∈ c, ∑ l ∈ d, ∑ i ∈ a, ∑ j ∈ b, f i j k l := by
  have h1 : ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ c, ∑ l ∈ d, f i j k l
      = ∑ i ∈ a, ∑ k ∈ c, ∑ j ∈ b, ∑ l ∈ d, f i j k l := sum_congr rfl fun i _ => sum_comm
  rw [h1, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have h2 : ∑ i ∈ a, ∑ j ∈ b, ∑ l ∈ d, f i j k l
      = ∑ i ∈ a, ∑ l ∈ d, ∑ j ∈ b, f i j k l := sum_congr rfl fun i _ => sum_comm
  rw [h2, sum_comm]

/-- tensor contraction -/
def SS (q : F → ℕ) (Φ : (F → ℕ) → (F → ℕ) → ℂ) (ω : F → ℕ → ℕ → ℂ) : ℂ :=
  ∑ k ∈ box q, ∑ l ∈ box q, Φ k l * ∏ f, ω f (k f) (l f)

/-- contraction with one edge cut -/
def Cut (q : F → ℕ) (Φ : (F → ℕ) → (F → ℕ) → ℂ) (ω : F → ℕ → ℕ → ℂ) (g : F) (i j : ℕ) : ℂ :=
  ∑ k ∈ box q, ∑ l ∈ box q,
    if k g = i ∧ l g = j then Φ k l * ∏ f ∈ univ.erase g, ω f (k f) (l f) else 0

lemma SS_cut (q : F → ℕ) (Φ ω) (g : F) :
    SS q Φ ω = ∑ i ∈ range (q g + 1), ∑ j ∈ range (q g + 1), ω g i j * Cut q Φ ω g i j := by
  unfold SS Cut
  simp only [mul_sum]
  rw [sum4]
  refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
  rw [sum_eq_single (k g), sum_eq_single (l g)]
  · rw [if_pos ⟨rfl, rfl⟩, ← mul_prod_erase univ _ (mem_univ g)]; ring
  · intro j _ hj; rw [if_neg (by rintro ⟨_, h⟩; exact hj h.symm), mul_zero]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (mem_box.mp hl g))) h
  · intro i _ hi; exact sum_eq_zero fun j _ => by
      rw [if_neg (by rintro ⟨h, _⟩; exact hi h.symm), mul_zero]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (mem_box.mp hk g))) h

lemma Cut_congr (q : F → ℕ) (Φ) {ω ω' : F → ℕ → ℕ → ℂ} (g : F) (h : ∀ f ≠ g, ω f = ω' f) :
    Cut q Φ ω g = Cut q Φ ω' g := by
  funext i j; unfold Cut
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [prod_congr rfl fun f hf => by rw [h f (ne_of_mem_erase hf)]]

/-- evaluation weights -/
def ev (q : F → ℕ) (x y : F → ℂ) (f : F) (i j : ℕ) : ℂ :=
  ((q f).choose i * x f ^ i) * ((q f).choose j * y f ^ j)

lemma ev_sum (n : ℕ) (a b : ℂ) (p : ℕ → ℕ → ℂ) :
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ((n.choose i * a^i) * (n.choose j * b^j)) * p i j
      = bi n n p a b := by
  unfold bi pol
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem contract {q : F → ℕ} {Φ : (F → ℕ) → (F → ℕ) → ℂ} {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    {α β : F → ℂ} (hp : ∀ f, Port (α f) (β f) (Hp u) (Hp v))
    (h : ∀ x y : F → ℂ, (∀ f, x f ∈ Hp u) → (∀ f, y f ∈ Hp v) → SS q Φ (ev q x y) ≠ 0)
    (T : Finset F) : ∀ x y : F → ℂ, (∀ f, x f ∈ Hp u) → (∀ f, y f ∈ Hp v) →
      SS q Φ (fun f => if f ∈ T then ker (α f) (β f) (q f) else ev q x y f) ≠ 0 := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | insert g T hg ih =>
    intro x y hx hy
    set ω := fun f => if f ∈ insert g T then ker (α f) (β f) (q f) else ev q x y f
    rw [SS_cut q Φ _ g]
    have hωg : ω g = ker (α g) (β g) (q g) := by simp [ω]
    rw [hωg]
    refine edge_ne hu hv (hp g) (q g) (Cut q Φ ω g) fun a ha b hb => ?_
    have := ih (Function.update x g a) (Function.update y g b)
      (fun f => by by_cases hf : f = g
                   · subst hf; simpa using ha
                   · simpa [hf] using hx f)
      (fun f => by by_cases hf : f = g
                   · subst hf; simpa using hb
                   · simpa [hf] using hy f)
    rw [SS_cut q Φ _ g] at this
    simp only [hg, ↓reduceIte, ev, Function.update_self] at this
    rw [ev_sum] at this
    rwa [Cut_congr q Φ g (ω' := ω)] at this
    intro f hf
    funext i j
    simp only [ω, mem_insert, hf, false_or]
    split_ifs <;> simp [ev, hf]

/-- normalised row polynomial -/
def rowpol (q : F → ℕ) (R : (F → ℕ) → ℝ) (x : F → ℂ) : ℂ :=
  ∑ k ∈ box q, (R k : ℂ) * ∏ f, ((q f).choose (k f) * x f ^ (k f))

/-- the partition function -/
noncomputable def Z {A : Type*} [CommRing A] [Algebra ℝ A] (q : F → ℕ) (R C : (F → ℕ) → ℝ)
    (π : Equiv.Perm F) (t : F → A) : A :=
  ∑ k ∈ box q, ∑ l ∈ box q, algebraMap ℝ A (R k * C l) *
    ∏ f, ker ((1 + t f) * algebraMap ℝ A (1/2)) ((1 - t f) * algebraMap ℝ A (1/2)) (q f) (k f) (l (π f))

lemma map_Z {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B)
    (q : F → ℕ) (R C) (π : Equiv.Perm F) (t : F → A) :
    φ (Z q R C π t) = Z q R C π (fun f => φ (t f)) := by
  unfold Z
  simp only [map_sum, map_mul, map_prod, AlgHom.commutes]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  congr 1
  refine prod_congr rfl fun f _ => ?_
  have := map_ker (φ : A →+* B) ((1 + t f) * algebraMap ℝ A (1/2)) ((1 - t f) * algebraMap ℝ A (1/2))
    (q f) (k f) (l (π f))
  simp only [RingHom.coe_coe, map_mul, map_add, map_sub, map_one, AlgHom.commutes] at this
  exact this

lemma Z_ofReal (q : F → ℕ) (R C) (π : Equiv.Perm F) (t : F → ℝ) :
    ((Z q R C π t : ℝ) : ℂ) = Z q R C π (fun f => (t f : ℂ)) :=
  map_Z (Algebra.ofId ℝ ℂ) q R C π t

/-- reindexing the box by a degree preserving permutation -/
lemma sum_box_comp {M : Type*} [AddCommMonoid M] {q : F → ℕ} {φ : Equiv.Perm F}
    (hφ : ∀ f, q (φ f) = q f) (g : (F → ℕ) → M) :
    ∑ k ∈ box q, g (k ∘ φ) = ∑ k ∈ box q, g k := by
  refine sum_nbij' (fun k => k ∘ φ) (fun k => k ∘ φ.symm) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_box] at hk ⊢; intro f; simpa [hφ] using hk (φ f)
  · intro k hk; rw [mem_box] at hk ⊢; intro f
    have := hk (φ.symm f); have h2 := hφ (φ.symm f)
    simp at h2 ⊢; omega
  · intro k _; funext f; simp
  · intro k _; funext f; simp
  · intro k _; rfl

lemma symm_q {q : F → ℕ} {φ : Equiv.Perm F} (hφ : ∀ f, q (φ f) = q f) (f) : q (φ.symm f) = q f := by
  have := hφ (φ.symm f); simpa using this.symm

/-- gauge transformations -/
lemma Z_gauge {A : Type*} [CommRing A] [Algebra ℝ A] {q : F → ℕ} {R C : (F → ℕ) → ℝ}
    {φ ψ : Equiv.Perm F} (hφ : ∀ f, q (φ f) = q f) (hψ : ∀ f, q (ψ f) = q f)
    (hR : ∀ k, R (k ∘ φ) = R k) (hC : ∀ k, C (k ∘ ψ) = C k)
    (π : Equiv.Perm F) (t : F → A) :
    Z q R C (ψ * π * φ⁻¹) (fun f => t (φ⁻¹ f)) = Z q R C π t := by
  symm
  unfold Z
  rw [← sum_box_comp hφ]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_box_comp hψ]
  refine sum_congr rfl fun l _ => ?_
  rw [hR, hC]
  congr 1
  rw [← Equiv.prod_comp φ⁻¹]
  refine prod_congr rfl fun f _ => ?_
  have : q (φ⁻¹ f) = q f := symm_q hφ f
  have e1 : (k ∘ φ) (φ⁻¹ f) = k f := by simp
  rw [this, e1]; rfl

/-- complex tensor form -/
lemma Z_eq_SS {q : F → ℕ} (R C) {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) (t : F → ℂ) :
    Z q R C π t = SS q (fun k l => ((R k * C (l ∘ π.symm) : ℝ) : ℂ))
      (fun f => ker ((1 + t f)/2) ((1 - t f)/2) (q f)) := by
  unfold Z SS
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_box_comp (symm_q hπ)]
  refine sum_congr rfl fun l _ => ?_
  simp [div_eq_mul_inv]

lemma rowpol_comp {q : F → ℕ} (C) {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) (y : F → ℂ) :
    rowpol q (fun l => C (l ∘ π.symm)) y = rowpol q C (y ∘ π.symm) := by
  unfold rowpol
  rw [← sum_box_comp hπ]
  refine sum_congr rfl fun l _ => ?_
  have : (l ∘ π) ∘ π.symm = l := by funext f; simp
  change (C ((l ∘ π) ∘ π.symm) : ℂ) * _ = _
  rw [this]
  congr 1
  rw [← Equiv.prod_comp π.symm]
  exact prod_congr rfl fun f _ => by simp [symm_q hπ]

lemma SS_ev (q : F → ℕ) (R C : (F → ℕ) → ℝ) (x y : F → ℂ) :
    SS q (fun k l => ((R k * C l : ℝ) : ℂ)) (ev q x y) = rowpol q R x * rowpol q C y := by
  unfold SS rowpol
  rw [sum_mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  simp only [ev, prod_mul_distrib]; push_cast; ring

/-- nonvanishing data for the vertex polynomials -/
def NV (q : F → ℕ) (R : (F → ℕ) → ℝ) : Prop :=
  ∀ u : ℂ, 0 < u.re → ∀ x : F → ℂ, (∀ f, x f ∈ Hp u) → rowpol q R x ≠ 0

lemma base_ne {q : F → ℕ} {R C} {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f)
    (hR : NV q R) (hC : NV q C) {u : ℂ} (hu : 0 < u.re) (x y : F → ℂ)
    (hx : ∀ f, x f ∈ Hp u) (hy : ∀ f, y f ∈ Hp (starRingEnd ℂ u)) :
    SS q (fun k l => ((R k * C (l ∘ π.symm) : ℝ) : ℂ)) (ev q x y) ≠ 0 := by
  rw [SS_ev q R (fun l => C (l ∘ π.symm)), rowpol_comp C hπ]
  exact mul_ne_zero (hR u hu x hx) (hC _ (by simpa) _ fun f => hy _)

/-- **Zero freeness.** -/
theorem Z_ne {q : F → ℕ} {R C} {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f)
    (hR : NV q R) (hC : NV q C) {t : F → ℂ} (ht : ∀ f, ‖t f‖ < 1) : Z q R C π t ≠ 0 := by
  rw [Z_eq_SS R C hπ]
  have h1 : (1:ℂ) ∈ Hp 1 := by change 0 < Complex.re _; simp
  have := contract (q := q) (Φ := fun k l => ((R k * C (l ∘ π.symm) : ℝ) : ℂ)) (u := 1) (v := 1)
    one_ne_zero one_ne_zero (α := fun f => (1+t f)/2) (β := fun f => (1-t f)/2)
    (fun f => port_disk (ht f)) (fun x y hx hy => base_ne hπ hR hC (u := 1) (by simp) x y hx
      (by simpa using hy)) univ (fun _ => 1) (fun _ => 1) (fun _ => h1) (fun _ => h1)
  simpa using this

/-- real cut array -/
def CutR (q : F → ℕ) (Φ : (F → ℕ) → (F → ℕ) → ℝ) (ω : F → ℕ → ℕ → ℝ) (g : F) (i j : ℕ) : ℝ :=
  ∑ k ∈ box q, ∑ l ∈ box q,
    if k g = i ∧ l g = j then Φ k l * ∏ f ∈ univ.erase g, ω f (k f) (l f) else 0

theorem cut_frame {q : F → ℕ} {R C} {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f)
    (hR : NV q R) (hC : NV q C) {a b : ℝ} (hb : 0 < b) (hab : b < a) (g : F) :
    Fr (q g) (q g) (CutR q (fun k l => R k * C (l ∘ π.symm)) (fun f => ker a b (q f)) g) := by
  intro u hu x hx y hy
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have := contract (q := q) (Φ := fun k l => ((R k * C (l ∘ π.symm) : ℝ) : ℂ)) (u := u)
    (v := starRingEnd ℂ u) hu0 (by simpa using hu0) (α := fun _ => (a:ℂ)) (β := fun _ => (b:ℂ))
    (fun f => port_real hb hab.le hu) (fun x y hx hy => base_ne hπ hR hC hu x y hx hy)
    (univ.erase g) (fun _ => x) (fun _ => y) (fun _ => hx) (fun _ => hy)
  rw [SS_cut q _ _ g] at this
  simp only [mem_erase, ne_eq, not_true_eq_false, mem_univ, and_true, ↓reduceIte, ev] at this
  rw [ev_sum] at this
  convert this using 2
  funext i j
  unfold CutR Cut
  push_cast
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  split_ifs with h
  · rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun f hf => ?_
    rw [if_pos (ne_of_mem_erase hf)]
    exact map_ker Complex.ofRealHom a b _ _ _
  · rfl

end Part
end LiftStep

end PartC

section PartD
open Finset

namespace LiftStep

section Part
variable {F : Type} [Fintype F] [DecidableEq F]

/-! ### Dependence on one variable -/

open Polynomial in
lemma ker_natDegree {a b : ℂ[X]} (ha : a.natDegree ≤ 1) (hb : b.natDegree ≤ 1) :
    ∀ q k l, (ker a b q k l).natDegree ≤ q := by
  intro q
  induction q with
  | zero => intro k l; simp only [ker]; split_ifs <;> simp
  | succ q ih =>
    intro k l
    simp only [ker]
    have z : ((0:ℂ[X])).natDegree ≤ q := by simp
    have h1 : (ker a b q k l + if 1 ≤ k ∧ 1 ≤ l then ker a b q (k-1) (l-1) else 0).natDegree ≤ q :=
      natDegree_add_le_of_degree_le (ih _ _) (by split_ifs; exacts [ih _ _, z])
    have h2 : ((if 1 ≤ k then ker a b q (k-1) l else 0)
        + if 1 ≤ l then ker a b q k (l-1) else 0).natDegree ≤ q :=
      natDegree_add_le_of_degree_le (by split_ifs; exacts [ih _ _, z]) (by split_ifs; exacts [ih _ _, z])
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_mul_le_of_le ha h1).trans (by omega)
    · exact (natDegree_mul_le_of_le hb h2).trans (by omega)

open Polynomial in
/-- `Z` as a polynomial in the variable `g` -/
noncomputable def Zp (q : F → ℕ) (R C : (F → ℕ) → ℝ) (π : Equiv.Perm F) (t : F → ℂ) (g : F) : ℂ[X] :=
  Z q R C π (Function.update (fun f => Polynomial.C (t f)) g X)

open Polynomial in
lemma Zp_eval (q : F → ℕ) (R C) (π : Equiv.Perm F) (t : F → ℂ) (g : F) (w : ℂ) :
    (Zp q R C π t g).eval w = Z q R C π (Function.update t g w) := by
  have := map_Z ((Polynomial.aeval w : ℂ[X] →ₐ[ℂ] ℂ).restrictScalars ℝ) q R C π
    (Function.update (fun f => Polynomial.C (t f)) g X)
  simp only [AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval] at this
  unfold Zp
  rw [this]
  congr 1
  funext f
  by_cases h : f = g
  · subst h; simp
  · simp [h]

open Polynomial in
lemma Zp_deg (q : F → ℕ) (R C) (π : Equiv.Perm F) (t : F → ℂ) (g : F) :
    (Zp q R C π t g).natDegree ≤ q g := by
  unfold Zp Z
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  have hc : ∀ r : ℝ, (algebraMap ℝ ℂ[X] r).natDegree = 0 := fun r => by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ ℂ[X]]; exact natDegree_C _
  refine (natDegree_mul_le_of_le (hc _).le (natDegree_prod_le _ _)).trans ?_
  rw [zero_add, ← add_sum_erase _ _ (mem_univ g)]
  have h0 : ∑ f ∈ univ.erase g, (ker
      ((1 + Function.update (fun f => Polynomial.C (t f)) g X f) * algebraMap ℝ ℂ[X] (1/2))
      ((1 - Function.update (fun f => Polynomial.C (t f)) g X f) * algebraMap ℝ ℂ[X] (1/2))
        (q f) (k f) (l (π f))).natDegree = 0 := by
    refine sum_eq_zero fun f hf => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hf), IsScalarTower.algebraMap_apply ℝ ℂ ℂ[X]]
    have e1 : (1 + Polynomial.C (t f)) * algebraMap ℂ ℂ[X] (algebraMap ℝ ℂ (1/2))
        = (Polynomial.C : ℂ →+* ℂ[X]) ((1 + t f) * algebraMap ℝ ℂ (1/2)) := by simp
    have e2 : (1 - Polynomial.C (t f)) * algebraMap ℂ ℂ[X] (algebraMap ℝ ℂ (1/2))
        = (Polynomial.C : ℂ →+* ℂ[X]) ((1 - t f) * algebraMap ℝ ℂ (1/2)) := by simp
    rw [e1, e2, ← map_ker]; exact natDegree_C _
  rw [h0, add_zero, Function.update_self]
  refine ker_natDegree ?_ ?_ _ _ _
  · refine (natDegree_mul_le_of_le (n := 0) (m := 1) ?_ (hc _).le)
    exact natDegree_add_le_of_degree_le (by simp) natDegree_X_le
  · refine (natDegree_mul_le_of_le (n := 0) (m := 1) ?_ (hc _).le)
    exact natDegree_sub_le_of_le natDegree_one.le natDegree_X_le

open Polynomial in
/-- Growth of a zero free polynomial in the unit disk. -/
lemma disk_bounds {P : ℂ[X]} {d : ℕ} (hd : P.natDegree ≤ d) (h : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖P.eval z‖ ≤ 2^d * ‖P.eval 0‖ ∧ (1 - ‖z‖)^d * ‖P.eval 0‖ ≤ ‖P.eval z‖ := by
  have hP : P ≠ 0 := by rintro rfl; exact h 0 (by simp) (by simp)
  have hsp := (IsAlgClosed.splits P).eq_prod_roots
  have ev : ∀ w, ‖P.eval w‖ = ‖P.leadingCoeff‖ * (P.roots.map fun r => ‖w - r‖).prod := by
    intro w
    conv_lhs => rw [hsp]
    rw [eval_mul, eval_C, norm_mul, eval_multiset_prod, Multiset.map_map]
    congr 1
    have : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map fun x => ‖x‖).prod := fun m =>
      map_multiset_prod (normHom : ℂ →*₀ ℝ) m
    rw [this, Multiset.map_map]
    simp
  have hr : ∀ r ∈ P.roots, 1 ≤ ‖r‖ := by
    intro r hr
    by_contra hc
    exact h r (not_le.mp hc) ((mem_roots hP).mp hr)
  have hc : Multiset.card P.roots ≤ d := (card_roots' P).trans hd
  have gen : ∀ s : Multiset ℂ, (∀ r ∈ s, 1 ≤ ‖r‖) →
      0 ≤ (s.map fun r => ‖(0:ℂ) - r‖).prod ∧
      (s.map fun r => ‖z - r‖).prod ≤ 2^(Multiset.card s) * (s.map fun r => ‖(0:ℂ) - r‖).prod ∧
      (1-‖z‖)^(Multiset.card s) * (s.map fun r => ‖(0:ℂ) - r‖).prod ≤ (s.map fun r => ‖z - r‖).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro hs
      obtain ⟨h0, h1, h2⟩ := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
      have hr := hs r (Multiset.mem_cons_self _ _)
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, zero_sub, norm_neg] at *
      have a1 : ‖z - r‖ ≤ 2 * ‖r‖ := (norm_sub_le _ _).trans (by linarith)
      have a2 : (1-‖z‖) * ‖r‖ ≤ ‖z - r‖ := by
        have := norm_sub_norm_le r z
        rw [norm_sub_rev] at this
        nlinarith [norm_nonneg z]
      have a3 : 0 < 1 - ‖z‖ := by linarith
      have a4 : 0 ≤ (s.map fun r => ‖z - r‖).prod :=
        Multiset.prod_nonneg fun x hx => by
          obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _
      refine ⟨by positivity, ?_, ?_⟩
      · calc _ ≤ (2*‖r‖) * (2^(Multiset.card s) * (s.map fun r => ‖r‖).prod) := by gcongr
          _ = _ := by ring
      · calc _ = ((1-‖z‖) * ‖r‖) * ((1-‖z‖)^(Multiset.card s) * (s.map fun r => ‖r‖).prod) := by ring
          _ ≤ _ := by gcongr
  obtain ⟨h0, h1, h2⟩ := gen P.roots hr
  rw [ev z, ev 0]
  have a3 : 0 < 1 - ‖z‖ := by linarith
  constructor
  · calc _ ≤ ‖P.leadingCoeff‖ * (2^(Multiset.card P.roots) * (P.roots.map fun r => ‖(0:ℂ) - r‖).prod) := by
          gcongr
      _ ≤ ‖P.leadingCoeff‖ * (2^d * (P.roots.map fun r => ‖(0:ℂ) - r‖).prod) := by
          gcongr; norm_num
      _ = _ := by ring
  · calc _ = ‖P.leadingCoeff‖ * ((1-‖z‖)^d * (P.roots.map fun r => ‖(0:ℂ) - r‖).prod) := by ring
      _ ≤ ‖P.leadingCoeff‖ * ((1-‖z‖)^(Multiset.card P.roots) * (P.roots.map fun r => ‖(0:ℂ) - r‖).prod) := by
          gcongr ?_ * (?_ * _)
          exact pow_le_pow_of_le_one a3.le (by linarith [norm_nonneg z]) hc
      _ ≤ _ := by gcongr

/-- switch off the variables in `D` -/
def off (D : Finset F) (t : F → ℂ) : F → ℂ := fun f => if f ∈ D then 0 else t f

theorem off_bounds {q : F → ℕ} {R C} {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f)
    (hR : NV q R) (hC : NV q C) {t : F → ℂ} {ρ : ℝ} (hρ : ρ < 1) (ht : ∀ f, ‖t f‖ ≤ ρ) (D : Finset F) :
    ‖Z q R C π t‖ ≤ 2^(∑ f ∈ D, q f) * ‖Z q R C π (off D t)‖ ∧
    (1-ρ)^(∑ f ∈ D, q f) * ‖Z q R C π (off D t)‖ ≤ ‖Z q R C π t‖ := by
  induction D using Finset.induction_on with
  | empty =>
    have : off ∅ t = t := by funext f; simp [off]
    simp [this]
  | insert g D hg ih =>
    set s := off D t
    have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (ht g)
    have hs : ∀ f, ‖s f‖ < 1 := fun f => by
      simp only [s, off]; split_ifs
      · simp
      · exact (ht f).trans_lt hρ
    have e : off (insert g D) t = Function.update s g 0 := by
      funext f
      by_cases hf : f = g
      · subst hf; simp [off]
      · simp [off, s, hf]
    have sg : s g = t g := by simp [s, off, hg]
    have hz : ‖s g‖ < 1 := hs g
    have := disk_bounds (Zp_deg q R C π s g) (fun z hz' => by
      rw [Zp_eval]
      refine Z_ne hπ hR hC fun f => ?_
      by_cases hf : f = g
      · subst hf; simpa using hz'
      · simpa [hf] using hs f) hz
    rw [Zp_eval, Zp_eval, Function.update_eq_self, ← e] at this
    rw [sum_insert hg, pow_add, pow_add]
    have h1ρ : 0 < 1 - ρ := by linarith
    constructor
    · calc _ ≤ _ := ih.1
        _ ≤ 2^(∑ f ∈ D, q f) * (2^(q g) * ‖Z q R C π (off (insert g D) t)‖) := by
            gcongr; exact this.1
        _ = _ := by ring
    · calc _ = (1-ρ)^(∑ f ∈ D, q f) * ((1-ρ)^(q g) * ‖Z q R C π (off (insert g D) t)‖) := by ring
        _ ≤ (1-ρ)^(∑ f ∈ D, q f) * ‖Z q R C π s‖ := by
            gcongr
            refine le_trans ?_ this.2
            gcongr
            rw [sg]; exact ht g
        _ ≤ _ := ih.2

/-! ### Irrelevance of the matching where the noise is total -/

lemma Z_irrel {q : F → ℕ} {R C} {π π' : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f)
    (hπ' : ∀ f, q (π' f) = q f) {t : F → ℂ} (h : ∀ f, t f ≠ 0 → π f = π' f) :
    Z q R C π t = Z q R C π' t := by
  unfold Z
  refine sum_congr rfl fun k _ => sum_congr rfl fun l hl => ?_
  congr 1
  -- divide by the binomials
  have hcl : ∀ f, ((q f).choose (l f) : ℂ) ≠ 0 := fun f => by
    exact_mod_cast (Nat.choose_pos (mem_box.mp hl f)).ne'
  have key : ∀ σ : Equiv.Perm F, (∀ f, q (σ f) = q f) →
      ∏ f, ker ((1 + t f) * algebraMap ℝ ℂ (1/2)) ((1 - t f) * algebraMap ℝ ℂ (1/2)) (q f) (k f) (l (σ f))
      = (∏ f, ((q f).choose (l f) : ℂ)) *
        ∏ f, ker ((1 + t f) * algebraMap ℝ ℂ (1/2)) ((1 - t f) * algebraMap ℝ ℂ (1/2)) (q f) (k f) (l (σ f))
          / ((q f).choose (l (σ f)) : ℂ) := by
    intro σ hσ
    have : ∏ f, ((q f).choose (l f) : ℂ) = ∏ f, ((q f).choose (l (σ f)) : ℂ) := by
      rw [← Equiv.prod_comp σ]; exact prod_congr rfl fun f _ => by rw [hσ]
    rw [this, ← prod_mul_distrib]
    refine prod_congr rfl fun f _ => ?_
    have h0 : ((q f).choose (l (σ f)) : ℂ) ≠ 0 := by have := hcl (σ f); rwa [hσ] at this
    field_simp
  rw [key π hπ, key π' hπ']
  congr 1
  refine prod_congr rfl fun f _ => ?_
  by_cases h0 : t f = 0
  · have a1 : ((q f).choose (l (π f)) : ℂ) ≠ 0 := by have := hcl (π f); rwa [hπ] at this
    have a2 : ((q f).choose (l (π' f)) : ℂ) ≠ 0 := by have := hcl (π' f); rwa [hπ'] at this
    simp only [h0, add_zero, sub_zero, ker_half]
    field_simp
  · rw [h f h0]

end Part

/-! ### Schwarz -/

open Polynomial in
lemma schwarz {P Q : ℂ[X]} {r : ℕ} (hd : X^r ∣ P - Q) {K ρ t : ℝ} (hρ0 : 0 < ρ) (hK : 0 ≤ K)
    (hQ : ∀ z : ℂ, ‖z‖ ≤ ρ → Q.eval z ≠ 0) (hPQ : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖P.eval z‖ ≤ K * ‖Q.eval z‖)
    (ht0 : 0 ≤ t) (ht : t ≤ ρ) :
    ‖P.eval (t:ℂ)‖ ≤ (1 + (K+1) * (t/ρ)^r) * ‖Q.eval (t:ℂ)‖ := by
  obtain ⟨H, hH⟩ := hd
  have hev : ∀ z, P.eval z - Q.eval z = z^r * H.eval z := fun z => by
    have := congrArg (Polynomial.eval z) hH; simpa using this
  have hcl : closure (Metric.ball (0:ℂ) ρ) = Metric.closedBall 0 ρ := closure_ball 0 hρ0.ne'
  have main : ‖H.eval (t:ℂ) / Q.eval (t:ℂ)‖ ≤ (K+1)/ρ^r := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0:ℂ) ρ)
      Metric.isBounded_ball (f := fun z => H.eval z / Q.eval z) ?_ ?_ ?_
    · refine DifferentiableOn.diffContOnCl ?_
      rw [hcl]
      exact H.differentiable.differentiableOn.fun_div Q.differentiable.differentiableOn
        fun z hz => hQ z (by simpa using hz)
    · intro z hz
      rw [frontier_ball 0 hρ0.ne'] at hz
      have hz' : ‖z‖ = ρ := by simpa using hz
      have hq := norm_pos_iff.mpr (hQ z hz'.le)
      rw [norm_div, div_le_div_iff₀ hq (by positivity)]
      have h1 : ‖z^r * H.eval z‖ ≤ (K+1) * ‖Q.eval z‖ := by
        rw [← hev]
        calc _ ≤ ‖P.eval z‖ + ‖Q.eval z‖ := norm_sub_le _ _
          _ ≤ K * ‖Q.eval z‖ + ‖Q.eval z‖ := by gcongr; exact hPQ z hz'.le
          _ = _ := by ring
      rw [norm_mul, norm_pow, hz'] at h1
      linarith
    · rw [hcl]; simpa [abs_of_nonneg ht0] using ht
  have hqt : Q.eval (t:ℂ) ≠ 0 := hQ _ (by simpa [abs_of_nonneg ht0] using ht)
  have e : P.eval (t:ℂ) = Q.eval (t:ℂ) * (1 + (t:ℂ)^r * (H.eval (t:ℂ) / Q.eval (t:ℂ))) := by
    field_simp; linear_combination hev (t:ℂ)
  rw [e, norm_mul, mul_comm]
  gcongr
  calc _ ≤ ‖(1:ℂ)‖ + ‖(t:ℂ)^r * (H.eval (t:ℂ) / Q.eval (t:ℂ))‖ := norm_add_le _ _
    _ ≤ 1 + t^r * ((K+1)/ρ^r) := by
        rw [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
        gcongr
    _ = _ := by rw [div_pow]; ring

/-! ### Order of vanishing from small supports -/

lemma order_of_small {E : Type} [Fintype E] [DecidableEq E] (p : MvPolynomial E ℂ) (r : ℕ)
    (h : ∀ s : E → ℂ, (univ.filter fun e => s e ≠ 0).card < r → MvPolynomial.eval s p = 0) :
    (Polynomial.X : Polynomial ℂ)^r ∣ MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial ℂ)) p := by
  have hc : ∀ n ∈ p.support, r ≤ n.support.card := by
    intro n hn
    by_contra hlt
    push Not at hlt
    set T := n.support
    set φ : MvPolynomial E ℂ →ₐ[ℂ] MvPolynomial E ℂ :=
      MvPolynomial.aeval (fun e => if e ∈ T then MvPolynomial.X e else 0)
    have h0 : φ p = 0 := by
      apply MvPolynomial.funext
      intro s
      rw [map_zero]
      have : MvPolynomial.eval s (φ p) = MvPolynomial.eval (fun e => if e ∈ T then s e else 0) p := by
        have : (MvPolynomial.aeval s).comp φ = MvPolynomial.aeval (fun e => if e ∈ T then s e else 0) := by
          ext e; simp only [φ, AlgHom.comp_apply, MvPolynomial.aeval_X]; split_ifs <;> simp
        have := DFunLike.congr_fun this p
        simpa [MvPolynomial.aeval_eq_eval] using this
      rw [this]
      apply h
      refine lt_of_le_of_lt (card_le_card ?_) hlt
      intro e he
      by_contra hh
      simp [hh] at he
    have h1 : MvPolynomial.coeff n (φ p) = MvPolynomial.coeff n p := by
      have hφ : ∀ m : E →₀ ℕ, ∀ c : ℂ, φ (MvPolynomial.monomial m c)
          = if m.support ⊆ T then MvPolynomial.monomial m c else 0 := by
        intro m c
        simp only [φ, MvPolynomial.aeval_monomial]
        split_ifs with hm
        · rw [MvPolynomial.monomial_eq]
          congr 1
          refine Finsupp.prod_congr fun e he => ?_
          rw [if_pos (hm he)]
        · obtain ⟨e, he, he'⟩ := not_subset.mp hm
          rw [Finsupp.prod, prod_eq_zero he, mul_zero]
          rw [if_neg he', zero_pow (Finsupp.mem_support_iff.mp he)]
      conv_lhs => rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
      rw [sum_eq_single n]
      · rw [hφ, if_pos (subset_refl _)]; simp
      · intro m _ hm; rw [hφ]; split_ifs
        · rw [MvPolynomial.coeff_monomial, if_neg hm]
        · simp
      · intro hn'; exact absurd hn hn'
    rw [h0, MvPolynomial.coeff_zero] at h1
    exact MvPolynomial.mem_support_iff.mp hn h1.symm
  rw [p.as_sum, map_sum]
  refine dvd_sum fun n hn => ?_
  rw [MvPolynomial.aeval_monomial]
  refine Dvd.dvd.mul_left ?_ _
  rw [Finsupp.prod, prod_pow_eq_pow_sum]
  apply pow_dvd_pow
  refine (hc n hn).trans ?_
  rw [card_eq_sum_ones]
  exact sum_le_sum fun e he => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp he)

end LiftStep

end PartD

section PartE
open Finset

namespace LiftStep

section Cov
variable {F : Type} [Fintype F] [DecidableEq F] {N : Type} [Fintype N] [DecidableEq N]

/-- vertex weights of a cover -/
def Rc (N : Type) [Fintype N] (R : (F → ℕ) → ℝ) (k : F × N → ℕ) : ℝ := ∏ i : N, R fun f => k (f, i)

/-- labels -/
def qc (N : Type) (q : F → ℕ) : F × N → ℕ := fun x => q x.1

/-- matching of a cover -/
def cv (π : Equiv.Perm F) (τ : F → Equiv.Perm N) : Equiv.Perm (F × N) where
  toFun x := (π x.1, τ x.1 x.2)
  invFun y := (π.symm y.1, (τ (π.symm y.1)).symm y.2)
  left_inv x := by simp
  right_inv y := by simp

@[simp] lemma cv_apply (π : Equiv.Perm F) (τ : F → Equiv.Perm N) (x) :
    cv π τ x = (π x.1, τ x.1 x.2) := rfl

lemma cv_q {q : F → ℕ} {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) (τ : F → Equiv.Perm N) (x) :
    qc N q (cv π τ x) = qc N q x := hπ x.1

lemma sum_box_cover {A : Type*} [CommSemiring A] (q : F → ℕ) (g : N → (F → ℕ) → A) :
    ∑ K ∈ box (qc N q), ∏ i, g i (fun f => K (f, i)) = ∏ i, ∑ k ∈ box q, g i k := by
  rw [prod_univ_sum]
  refine sum_nbij' (fun K i f => K (f, i)) (fun G x => G x.2 x.1) ?_ ?_ ?_ ?_ ?_
  · intro K hK; rw [mem_box] at hK; rw [Fintype.mem_piFinset]; intro i; rw [mem_box]
    intro f; exact hK (f, i)
  · intro G hG; rw [Fintype.mem_piFinset] at hG; rw [mem_box]; intro x
    exact mem_box.mp (hG x.2) x.1
  · intro K _; rfl
  · intro G _; rfl
  · intro K _; rfl

lemma rowpol_cover (q : F → ℕ) (R) (x : F × N → ℂ) :
    rowpol (qc N q) (Rc N R) x = ∏ i, rowpol q R (fun f => x (f, i)) := by
  unfold rowpol
  rw [← sum_box_cover]
  refine sum_congr rfl fun K _ => ?_
  unfold Rc
  rw [Complex.ofReal_prod, Fintype.prod_prod_type_right, ← prod_mul_distrib]
  rfl

lemma NV.cover {q : F → ℕ} {R} (h : NV q R) : NV (qc N q) (Rc N R) := by
  intro u hu x hx
  rw [rowpol_cover]
  exact prod_ne_zero_iff.mpr fun i _ => h u hu _ fun f => hx _

/-- positivity data -/
structure Sup (q : F → ℕ) (R : (F → ℕ) → ℝ) : Prop where
  nn : ∀ k, 0 ≤ R k
  ex : ∃ k ∈ box q, 0 < R k
  ext : ∀ f, ∀ i ≤ q f, ∃ k ∈ box q, k f = i ∧ 0 < R k

lemma Sup.cover {q : F → ℕ} {R} (h : Sup q R) : Sup (qc N q) (Rc N R) := by
  obtain ⟨k0, hk0, hR0⟩ := h.ex
  refine ⟨fun k => prod_nonneg fun i _ => h.nn _, ⟨fun x => k0 x.1, ?_, ?_⟩, ?_⟩
  · rw [mem_box]; intro x; exact mem_box.mp hk0 x.1
  · exact prod_pos fun i _ => hR0
  · rintro ⟨f, i⟩ a ha
    obtain ⟨k, hk, hkf, hR⟩ := h.ext f a ha
    refine ⟨fun x => if x.2 = i then k x.1 else k0 x.1, ?_, by simpa using hkf, ?_⟩
    · rw [mem_box]; intro x; split_ifs
      · exact mem_box.mp hk x.1
      · exact mem_box.mp hk0 x.1
    · refine prod_pos fun j _ => ?_
      by_cases hj : j = i <;> simp [hj, hR, hR0]

/-- matching which acts separately on each block -/
def bl (ϖ : N → Equiv.Perm F) : Equiv.Perm (F × N) where
  toFun x := (ϖ x.2 x.1, x.2)
  invFun y := ((ϖ y.2).symm y.1, y.2)
  left_inv x := by simp
  right_inv y := by simp

lemma Z_block {A : Type*} [CommRing A] [Algebra ℝ A] (q : F → ℕ) (R C) (ϖ : N → Equiv.Perm F)
    (t : F × N → A) :
    Z (qc N q) (Rc N R) (Rc N C) (bl ϖ) t = ∏ i, Z q R C (ϖ i) (fun f => t (f, i)) := by
  unfold Z
  rw [← sum_box_cover (N := N) q (fun i k => ∑ l ∈ box q, algebraMap ℝ A (R k * C l) *
    ∏ f, ker ((1 + t (f,i)) * algebraMap ℝ A (1/2)) ((1 - t (f,i)) * algebraMap ℝ A (1/2)) (q f)
      (k f) (l (ϖ i f)))]
  refine sum_congr rfl fun K _ => ?_
  rw [← sum_box_cover (N := N) q (fun i l => algebraMap ℝ A (R (fun f => K (f,i)) * C l) *
    ∏ f, ker ((1 + t (f,i)) * algebraMap ℝ A (1/2)) ((1 - t (f,i)) * algebraMap ℝ A (1/2)) (q f)
      (K (f,i)) (l (ϖ i f)))]
  refine sum_congr rfl fun L _ => ?_
  rw [prod_mul_distrib, Fintype.prod_prod_type_right]
  congr 1
  unfold Rc
  rw [← prod_mul_distrib, map_prod]

/-! ### Positivity of `Z` -/

lemma half_a (t : ℝ) : (1 + t) * algebraMap ℝ ℝ (1/2) = (1+t)/2 := by simp; ring
lemma half_b (t : ℝ) : (1 - t) * algebraMap ℝ ℝ (1/2) = (1-t)/2 := by simp; ring

lemma Z_pos {q : F → ℕ} {R C} {π : Equiv.Perm F} (hR : Sup q R) (hC : Sup q C)
    (hπ : ∀ f, q (π f) = q f) {t : F → ℝ} (h0 : ∀ f, 0 ≤ t f) (h1 : ∀ f, t f < 1) :
    0 < Z q R C π t := by
  obtain ⟨k0, hk0, hR0⟩ := hR.ex
  obtain ⟨l0, hl0, hC0⟩ := hC.ex
  have nn : ∀ k l, 0 ≤ algebraMap ℝ ℝ (R k * C l) * ∏ f, ker ((1 + t f) * algebraMap ℝ ℝ (1/2))
      ((1 - t f) * algebraMap ℝ ℝ (1/2)) (q f) (k f) (l (π f)) := fun k l => by
    refine mul_nonneg (mul_nonneg (hR.nn _) (hC.nn _)) (prod_nonneg fun f _ => ?_)
    rw [half_a, half_b]
    exact ker_nonneg (by linarith [h0 f]) (by linarith [h1 f]) _ _ _
  unfold Z
  refine sum_pos' (fun k _ => sum_nonneg fun l _ => nn k l) ⟨k0, hk0, ?_⟩
  refine sum_pos' (fun l _ => nn k0 l) ⟨l0, hl0, ?_⟩
  refine mul_pos (mul_pos hR0 hC0) (prod_pos fun f _ => ?_)
  rw [half_a, half_b]
  refine ker_pos (by linarith [h0 f]) (by linarith [h1 f]) _ _ _ (mem_box.mp hk0 f) ?_
  have := mem_box.mp hl0 (π f); rwa [hπ] at this

/-! ### Crossing one edge -/

lemma tp_ineq {n : ℕ} {c K : ℕ → ℕ → ℝ} (hc : TP2 n c) (hK : TP2 n K) :
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1),
      c i j * c i' j' * (K i j' * K i' j) ≤
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1),
      c i j * c i' j' * (K i j * K i' j') := by
  set A := ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1),
      c i j * c i' j' * (K i j' * K i' j)
  set B := ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1),
      c i j * c i' j' * (K i j * K i' j')
  have sw : ∀ f : ℕ → ℕ → ℕ → ℕ → ℝ,
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1), f i j i' j'
      = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1), f i j' i' j := by
    intro f
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_congr rfl fun i' _ => sum_comm (s := range (n+1)) (t := range (n+1)), sum_comm]
  have hA : A = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1),
      c i j' * c i' j * (K i j * K i' j') := sw _
  have hB : B = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1),
      c i j' * c i' j * (K i j' * K i' j) := sw _
  have h : 0 ≤ (B - A) + (B - A) := by
    nth_rewrite 2 [hA, hB]
    simp only [A, B, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => sum_nonneg fun i' hi' =>
      sum_nonneg fun j' hj' => ?_
    have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hj := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi')
    have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj')
    have e : c i j * c i' j' * (K i j * K i' j') - c i j * c i' j' * (K i j' * K i' j)
        + (c i j' * c i' j * (K i j' * K i' j) - c i j' * c i' j * (K i j * K i' j'))
        = (c i j * c i' j' - c i j' * c i' j) * (K i j * K i' j' - K i j' * K i' j) := by ring
    rw [e]
    rcases le_total i i' with h1 | h1 <;> rcases le_total j j' with h2 | h2
    · have := hc i i' j j' h1 hi' h2 hj'; have := hK i i' j j' h1 hi' h2 hj'
      apply mul_nonneg <;> nlinarith
    · have := hc i i' j' j h1 hi' h2 hj; have := hK i i' j' j h1 hi' h2 hj
      apply mul_nonneg_of_nonpos_of_nonpos <;> nlinarith
    · have := hc i' i j j' h1 hi h2 hj'; have := hK i' i j j' h1 hi h2 hj'
      apply mul_nonneg_of_nonpos_of_nonpos <;> nlinarith
    · have := hc i' i j' j h1 hi h2 hj; have := hK i' i j' j h1 hi h2 hj
      apply mul_nonneg <;> nlinarith
  linarith

/-- crossing pattern of a double cover -/
def dbl (U : Finset F) (f : F) : Equiv.Perm Bool := if f ∈ U then Equiv.boolNot else 1

lemma sum_box_bool {M : Type*} [AddCommMonoid M] (q : F → ℕ) (G : (F → ℕ) → (F → ℕ) → M) :
    ∑ K ∈ box (qc Bool q), G (fun f => K (f, false)) (fun f => K (f, true))
      = ∑ k ∈ box q, ∑ k' ∈ box q, G k k' := by
  rw [← sum_product']
  refine sum_nbij' (fun K => (fun f => K (f, false), fun f => K (f, true)))
    (fun G x => if x.2 then G.2 x.1 else G.1 x.1) ?_ ?_ ?_ ?_ ?_
  · intro K hK; rw [mem_box] at hK; rw [mem_product, mem_box, mem_box]
    exact ⟨fun f => hK (f, _), fun f => hK (f, _)⟩
  · intro G hG; rw [mem_product, mem_box, mem_box] at hG; rw [mem_box]
    rintro ⟨f, b⟩; cases b
    · exact hG.1 f
    · exact hG.2 f
  · intro K _; funext x; obtain ⟨f, b⟩ := x; cases b <;> rfl
  · intro G _; rfl
  · intro K _; rfl

theorem cross_one {q : F → ℕ} {R C} {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f)
    (hR : NV q R) (hC : NV q C) (sR : Sup q R) (sC : Sup q C) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (g : F) :
    Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl {g})) (fun _ => t) ≤ (Z q R C π (fun _ => t))^2 := by
  set a := (1+t)/2 with ha
  set b := (1-t)/2 with hb
  have hb0 : 0 < b := by simp only [b]; linarith
  have hab : b < a := by simp only [a, b]; linarith
  set K := ker a b (q g)
  set m : (F → ℕ) → (F → ℕ) → ℝ := fun k l => R k * C l * ∏ f ∈ univ.erase g, ker a b (q f) (k f) (l (π f))
  set c : ℕ → ℕ → ℝ := fun i j => ∑ k ∈ box q, ∑ l ∈ box q, if k g = i ∧ l (π g) = j then m k l else 0
  have hcut : c = CutR q (fun k l => R k * C (l ∘ π.symm)) (fun f => ker a b (q f)) g := by
    funext i j
    simp only [c, CutR]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_box_comp (symm_q hπ)]
    refine sum_congr rfl fun l _ => ?_
    simp [m]
  have hcF : Fr (q g) (q g) c := by rw [hcut]; exact cut_frame hπ hR hC hb0 hab g
  have mnn : ∀ k l, 0 ≤ m k l := fun k l => mul_nonneg (mul_nonneg (sR.nn _) (sC.nn _))
    (prod_nonneg fun f _ => ker_nonneg (hb0.trans hab).le hb0.le _ _ _)
  have cpos : ∀ i ≤ q g, ∀ j ≤ q g, 0 < c i j := by
    intro i hi j hj
    obtain ⟨k, hk, hki, hRk⟩ := sR.ext g i hi
    obtain ⟨l, hl, hlj, hCl⟩ := sC.ext (π g) j (by rwa [hπ])
    have nn : ∀ k l, 0 ≤ if k g = i ∧ l (π g) = j then m k l else 0 := fun k l => by
      split_ifs; exacts [mnn _ _, le_rfl]
    refine sum_pos' (fun k _ => sum_nonneg fun l _ => nn k l) ⟨k, hk, ?_⟩
    refine sum_pos' (fun l _ => nn k l) ⟨l, hl, ?_⟩
    rw [if_pos ⟨hki, hlj⟩]
    refine mul_pos (mul_pos hRk hCl) (prod_pos fun f _ => ker_pos (hb0.trans hab) hb0 _ _ _
      (mem_box.mp hk f) ?_)
    have := mem_box.mp hl (π f); rwa [hπ] at this
  have hcT : TP2 (q g) c := hcF.tp2 cpos
  have hKT : TP2 (q g) K := ker_tp2 hb0 hab (q g)
  -- fibre sums
  have fib : ∀ h : ℕ → ℕ → ℝ, ∑ k ∈ box q, ∑ l ∈ box q, m k l * h (k g) (l (π g))
      = ∑ i ∈ range (q g + 1), ∑ j ∈ range (q g + 1), c i j * h i j := by
    intro h
    simp only [c, sum_mul]
    rw [sum4]
    refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
    rw [sum_eq_single (k g), sum_eq_single (l (π g))]
    · simp
    · intro j _ hj; rw [if_neg (by rintro ⟨_, h⟩; exact hj h.symm), zero_mul]
    · intro h; refine absurd (mem_range.mpr (Nat.lt_succ_of_le ?_)) h
      have := mem_box.mp hl (π g); rwa [hπ] at this
    · intro i _ hi; exact sum_eq_zero fun j _ => by
        rw [if_neg (by rintro ⟨h, _⟩; exact hi h.symm), zero_mul]
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (mem_box.mp hk g))) h
  have hZ : Z q R C π (fun _ => t) = ∑ i ∈ range (q g + 1), ∑ j ∈ range (q g + 1), c i j * K i j := by
    rw [← fib]
    unfold Z
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    simp only [half_a, half_b, ← ha, ← hb]
    rw [← mul_prod_erase univ _ (mem_univ g)]
    simp only [m, K, Algebra.algebraMap_self, RingHom.id_apply]; ring
  have hD : Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl {g})) (fun _ => t)
      = ∑ i ∈ range (q g + 1), ∑ j ∈ range (q g + 1), ∑ i' ∈ range (q g + 1), ∑ j' ∈ range (q g + 1),
        c i j * c i' j' * (K i j' * K i' j) := by
    have step : Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl {g})) (fun _ => t)
        = ∑ k ∈ box q, ∑ k' ∈ box q, ∑ l ∈ box q, ∑ l' ∈ box q,
          m k l * m k' l' * (K (k g) (l' (π g)) * K (k' g) (l (π g))) := by
      unfold Z
      refine Eq.trans ?_ (sum_box_bool q (fun k k' => ∑ l ∈ box q, ∑ l' ∈ box q,
        m k l * m k' l' * (K (k g) (l' (π g)) * K (k' g) (l (π g)))))
      refine sum_congr rfl fun kk _ => ?_
      refine Eq.trans ?_ (sum_box_bool q (fun l l' => m (fun f => kk (f, false)) l *
        m (fun f => kk (f, true)) l' * (K (kk (g, false)) (l' (π g)) * K (kk (g, true)) (l (π g)))))
      refine sum_congr rfl fun ll _ => ?_
      simp only [half_a, half_b, ← ha, ← hb]
      rw [Fintype.prod_prod_type, ← mul_prod_erase univ _ (mem_univ g)]
      have : ∀ f ∈ univ.erase g, ∏ y : Bool, ker a b (qc Bool q (f, y)) (kk (f, y)) (ll (cv π (dbl {g}) (f, y)))
          = ker a b (q f) (kk (f, false)) (ll (π f, false)) * ker a b (q f) (kk (f, true)) (ll (π f, true)) := by
        intro f hf
        rw [Fintype.prod_bool, mul_comm]
        simp [qc, dbl, ne_of_mem_erase hf]
      rw [prod_congr rfl this, prod_mul_distrib, Fintype.prod_bool]
      simp only [m, K, Rc, Fintype.prod_bool, qc, cv_apply, dbl, mem_singleton, ↓reduceIte,
        Algebra.algebraMap_self, RingHom.id_apply, Equiv.boolNot_apply, Bool.not_true, Bool.not_false]
      ring
    rw [step]
    calc _ = ∑ k ∈ box q, ∑ l ∈ box q, ∑ k' ∈ box q, ∑ l' ∈ box q,
          m k l * m k' l' * (K (k g) (l' (π g)) * K (k' g) (l (π g))) :=
          sum_congr rfl fun k _ => by rw [sum_comm]
      _ = ∑ k ∈ box q, ∑ l ∈ box q, m k l * (fun i j => ∑ i' ∈ range (q g + 1), ∑ j' ∈ range (q g + 1),
            c i' j' * (K i j' * K i' j)) (k g) (l (π g)) := by
          refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
          have e := fib (fun i' j' => K (k g) j' * K i' (l (π g)))
          beta_reduce at e ⊢
          rw [← e, mul_sum]
          refine sum_congr rfl fun k' _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun l' _ => by ring
      _ = _ := by
          refine (fib (fun i j => ∑ i' ∈ range (q g + 1), ∑ j' ∈ range (q g + 1),
            c i' j' * (K i j' * K i' j))).trans ?_
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          simp only [mul_sum]
          exact sum_congr rfl fun i' _ => sum_congr rfl fun j' _ => by ring
  rw [hD, hZ]
  refine (tp_ineq hcT hKT).trans_eq ?_
  rw [sq, sum_mul_sum]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun i' _ => sum_mul_sum _ _ _ _]
  rw [sum_congr rfl fun i _ => sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun i' _ =>
    sum_congr rfl fun j' _ => by ring

end Cov
end LiftStep

end PartE

section PartF
open Finset

namespace LiftStep

/-! ### Short chains -/

lemma chain_short {X : Type*} [DecidableEq X] (R : X → X → Prop) (T : Finset X)
    (hT : ∀ a b, R a b → b ∈ T) {x y : X} (h : Relation.ReflTransGen R x y) :
    ∃ n ≤ T.card, ∃ p : ℕ → X, p 0 = x ∧ p n = y ∧ ∀ i < n, R (p i) (p (i+1)) := by
  classical
  have ex : ∃ n, ∃ p : ℕ → X, p 0 = x ∧ p n = y ∧ ∀ i < n, R (p i) (p (i+1)) := by
    induction h with
    | refl => exact ⟨0, fun _ => x, rfl, rfl, by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, p, h0, hn, hp⟩ := ih
      refine ⟨n+1, fun i => if i ≤ n then p i else c, by simpa using h0, by simp, ?_⟩
      intro i hi
      rcases Nat.lt_or_ge i n with h1 | h1
      · simp only [h1.le, ↓reduceIte, Nat.succ_le_iff.mpr h1]; exact hp i h1
      · obtain rfl : i = n := by omega
        simpa [hn] using hbc
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  by_contra hlt
  push Not at hlt
  set n := Nat.find ex with hn
  obtain ⟨p, h0, hpn, hp⟩ := Nat.find_spec ex
  rw [← hn] at hpn hp
  obtain ⟨i, hi, j, hj, hij, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := range n) (t := T)
    (f := fun i => p (i+1)) (by simpa using hlt) (fun i hi => hT _ _ (hp i (by simpa using hi)))
  have hi := mem_range.mp hi
  have hj := mem_range.mp hj
  wlog hlt' : i < j generalizing i j
  · exact this j (mem_range.mpr hj) i (mem_range.mpr hi) hij.symm he.symm hj hi (by omega)
  refine Nat.find_min ex (m := n - (j-i)) (by omega) ⟨fun k => if k ≤ i+1 then p k else p (k+(j-i)), ?_, ?_, ?_⟩
  · simpa using h0
  · by_cases h : n - (j-i) ≤ i+1
    · have : n - (j-i) = i+1 := by omega
      simp only [h, ↓reduceIte, this]
      have e : j + 1 = n := by omega
      rw [if_pos le_rfl, he, e, hpn]
    · simp only [h, ↓reduceIte]
      rw [show n - (j-i) + (j-i) = n by omega, hpn]
  · intro k hk
    rcases lt_trichotomy k (i+1) with h | h | h
    · simp only [h.le, ↓reduceIte, Nat.succ_le_iff.mpr h]; exact hp k (by omega)
    · subst h
      simp only [le_refl, ↓reduceIte, show ¬ (i+1+1 ≤ i+1) by omega]
      rw [he, show i+1+1+(j-i) = j+1+1 by omega]
      exact hp (j+1) (by omega)
    · simp only [show ¬ (k ≤ i+1) by omega, show ¬ (k+1 ≤ i+1) by omega, ↓reduceIte]
      rw [show k+1+(j-i) = k+(j-i)+1 by omega]
      exact hp _ (by omega)

section Cov
variable {F : Type} [Fintype F] [DecidableEq F] {N : Type} [Fintype N] [DecidableEq N]
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- products of local vertex functions -/
def Loc (r : F → V) (R : (F → ℕ) → ℝ) : Prop :=
  ∃ ρ : V → (F → ℕ) → ℝ, (∀ v k k', (∀ f, r f = v → k f = k' f) → ρ v k = ρ v k') ∧
    ∀ k, R k = ∏ v, ρ v k

lemma Loc.cover {r : F → V} {R} (h : Loc r R) :
    Loc (fun x : F × N => (r x.1, x.2)) (Rc N R) := by
  obtain ⟨ρ, h1, h2⟩ := h
  refine ⟨fun v k => ρ v.1 fun f => k (f, v.2), ?_, ?_⟩
  · intro v k k' hk; exact h1 _ _ _ fun f hf => hk (f, v.2) (by simp [hf])
  · intro k; unfold Rc; simp only [h2]; rw [Fintype.prod_prod_type_right]

/-- relabelling of the sheets above each vertex -/
def ga (r : F → V) (g : V → Equiv.Perm N) : Equiv.Perm (F × N) := cv 1 fun f => g (r f)

@[simp] lemma ga_apply (r : F → V) (g : V → Equiv.Perm N) (x) : ga r g x = (x.1, g (r x.1) x.2) := rfl

lemma ga_inv (r : F → V) (g : V → Equiv.Perm N) (x) :
    (ga r g)⁻¹ x = (x.1, (g (r x.1))⁻¹ x.2) := rfl

lemma Loc.gauge {r : F → V} {R} (h : Loc r R) (g : V → Equiv.Perm N) (k : F × N → ℕ) :
    Rc N R (k ∘ ga r g) = Rc N R k := by
  obtain ⟨ρ, h1, h2⟩ := h
  unfold Rc
  simp only [h2]
  rw [prod_comm, prod_comm (s := (univ : Finset N))]
  refine prod_congr rfl fun v _ => ?_
  refine Eq.trans ?_ (Equiv.prod_comp (g v) (fun i => ρ v fun f => k (f, i)))
  refine prod_congr rfl fun i _ => h1 _ _ _ fun f hf => ?_
  simp [hf]

lemma Z_cover_gauge {q : F → ℕ} {R C} {r : F → V} {c : F → W} (hR : Loc r R) (hC : Loc c C)
    {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) {τ τ' : F → Equiv.Perm N}
    (g : V → Equiv.Perm N) (h : W → Equiv.Perm N) {s : F → ℂ}
    (H : ∀ f, s f ≠ 0 → τ' f * g (r f) = h (c (π f)) * τ f) :
    Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun x => s x.1) =
      Z (qc N q) (Rc N R) (Rc N C) (cv π τ') (fun x => s x.1) := by
  rw [← Z_gauge (φ := ga r g) (ψ := ga c h) (fun _ => rfl) (fun _ => rfl) (hR.gauge g) (hC.gauge h)]
  refine Z_irrel (π := ga c h * cv π τ * (ga r g)⁻¹) (fun x => ?_) (cv_q hπ τ') fun x hx => ?_
  · exact hπ x.1
  · have := H x.1 hx
    simp only [Equiv.Perm.mul_apply, ga_inv, cv_apply, ga_apply, Prod.mk.injEq, true_and]
    have e := congrArg (fun σ : Equiv.Perm N => σ ((g (r x.1))⁻¹ x.2)) this
    simpa using e.symm

/-! ### Neighbourhoods -/

/-- two edges sharing an end -/
def adj (r : F → V) (c : F → W) (x y : F) : Prop := r x = r y ∨ c x = c y

def near (r : F → V) (c : F → W) (n : ℕ) (x y : F) : Prop :=
  ∃ p : ℕ → F, p 0 = x ∧ p n = y ∧ ∀ i < n, adj r c (p i) (p (i+1))

lemma near_mono {r : F → V} {c : F → W} {n m : ℕ} (h : n ≤ m) {x y} (H : near r c n x y) :
    near r c m x y := by
  obtain ⟨p, h0, hn, hp⟩ := H
  refine ⟨fun i => p (min i n), by simpa using h0, by simpa [h] using hn, fun i _ => ?_⟩
  beta_reduce
  rcases Nat.lt_or_ge i n with h1 | h1
  · have := hp i h1
    rwa [show min i n = i by omega, show min (i+1) n = i+1 by omega]
  · rw [show min i n = n by omega, show min (i+1) n = n by omega]; exact Or.inl rfl

lemma near_symm {r : F → V} {c : F → W} {n : ℕ} {x y} (H : near r c n x y) : near r c n y x := by
  obtain ⟨p, h0, hn, hp⟩ := H
  refine ⟨fun i => p (n - i), by simpa using hn, by simpa using h0, fun i hi => ?_⟩
  have := hp (n-(i+1)) (by omega)
  rw [show n-(i+1)+1 = n-i by omega] at this
  exact this.imp Eq.symm Eq.symm

open Classical in
lemma near_card {r : F → V} {c : F → W} {Δ : ℕ} (hr : ∀ v, (univ.filter fun f => r f = v).card ≤ Δ)
    (hc : ∀ v, (univ.filter fun f => c f = v).card ≤ Δ) (x : F) (n : ℕ) :
    (univ.filter fun y => near r c n x y).card ≤ (2*Δ)^n := by
  induction n with
  | zero =>
    rw [pow_zero, card_le_one]
    intro a ha b hb
    obtain ⟨p, h0, h1, _⟩ := (mem_filter.mp ha).2
    obtain ⟨p', h0', h1', _⟩ := (mem_filter.mp hb).2
    rw [← h1, ← h1', h0, h0']
  | succ n ih =>
    have : (univ.filter fun y => near r c (n+1) x y) ⊆
        (univ.filter fun y => near r c n x y).biUnion fun z => univ.filter fun y => adj r c z y := by
      intro y hy
      obtain ⟨p, h0, h1, hp⟩ := (mem_filter.mp hy).2
      rw [mem_biUnion]
      refine ⟨p n, by simpa using ⟨p, h0, rfl, fun i hi => hp i (by omega)⟩, ?_⟩
      have := hp n (by omega)
      rw [h1] at this; simpa using this
    refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ (2*Δ) fun z _ => ?_).trans ?_)
    · have e : (univ.filter fun y => adj r c z y) =
          (univ.filter fun f => r f = r z) ∪ (univ.filter fun f => c f = c z) := by
        ext y; rw [mem_union, mem_filter, mem_filter, mem_filter]
        simp only [adj, mem_univ, true_and]
        exact or_congr eq_comm eq_comm
      rw [e]
      refine (card_union_le _ _).trans ?_
      have := hr (r z); have := hc (c z); omega
    · rw [pow_succ]; gcongr

/-! ### Two far crossings are independent up to high order -/

theorem far_eq {q : F → ℕ} {R C} {r : F → V} {c : F → W} (hR : Loc r R) (hC : Loc c C)
    {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) {U : Finset F} {g : F} {n : ℕ}
    (hU : ∀ u ∈ U, ¬ near r (c ∘ π) n g u) {s : F → ℂ}
    (hs : (univ.filter fun f => s f ≠ 0).card ≤ n) :
    Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl (insert g U))) (fun x => s x.1) *
      Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl ∅)) (fun x => s x.1) =
    Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl U)) (fun x => s x.1) *
      Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl {g})) (fun x => s x.1) := by
  classical
  set T := univ.filter fun f => s f ≠ 0
  set step : F → F → Prop := fun x y => y ∈ T ∧ adj r (c ∘ π) x y
  set A : Set F := {f | Relation.ReflTransGen step g f}
  have hAU : ∀ f ∈ A, f ∉ U := by
    intro f hf hfU
    obtain ⟨m, hm, p, h0, h1, hp⟩ := chain_short step T (fun a b h => h.1) hf
    exact hU f hfU (near_mono (hm.trans hs) ⟨p, h0, h1, fun i hi => (hp i hi).2⟩)
  have hgA : g ∈ A := Relation.ReflTransGen.refl
  have hAr : ∀ f ∈ T, (∃ x ∈ A, r x = r f) → f ∈ A := fun f hf ⟨x, hx, hxf⟩ =>
    Relation.ReflTransGen.tail hx ⟨hf, Or.inl hxf⟩
  have hAc : ∀ f ∈ T, (∃ x ∈ A, c (π x) = c (π f)) → f ∈ A := fun f hf ⟨x, hx, hxf⟩ =>
    Relation.ReflTransGen.tail hx ⟨hf, Or.inr hxf⟩
  set σ : V → Equiv.Perm Bool := fun v => if ∃ x ∈ A, r x = v then Equiv.boolNot else 1
  set κ : W → Equiv.Perm Bool := fun v => if ∃ x ∈ A, c (π x) = v then Equiv.boolNot else 1
  set ϖ : Bool → Equiv.Perm (F × Bool) := fun j => cv π (dbl (if j then ∅ else insert g U))
  set ϖ' : Bool → Equiv.Perm (F × Bool) := fun j => cv π (dbl (if j then {g} else U))
  have e1 := Z_block (N := Bool) (qc Bool q) (Rc Bool R) (Rc Bool C) ϖ (fun x => s x.1.1)
  have e2 := Z_block (N := Bool) (qc Bool q) (Rc Bool R) (Rc Bool C) ϖ' (fun x => s x.1.1)
  rw [Fintype.prod_bool] at e1 e2
  have key : Z (qc Bool (qc Bool q)) (Rc Bool (Rc Bool R)) (Rc Bool (Rc Bool C)) (bl ϖ) (fun x => s x.1.1)
      = Z (qc Bool (qc Bool q)) (Rc Bool (Rc Bool R)) (Rc Bool (Rc Bool C)) (bl ϖ') (fun x => s x.1.1) := by
    have hR' := hR.cover (N := Bool)
    have hC' := hC.cover (N := Bool)
    set φ := ga (N := Bool) (fun x : F × Bool => (r x.1, x.2)) (fun v => σ v.1)
    set ψ := ga (N := Bool) (fun x : F × Bool => (c x.1, x.2)) (fun v => κ v.1)
    rw [← Z_gauge (φ := φ) (ψ := ψ) (fun _ => rfl) (fun _ => rfl) (hR'.gauge _) (hC'.gauge _)]
    refine Z_irrel (fun x => ?_) (fun x => ?_) fun x hx => ?_
    · exact hπ x.1.1
    · exact hπ x.1.1
    · obtain ⟨⟨f, b⟩, j⟩ := x
      have hfT : f ∈ T := mem_filter.mpr ⟨mem_univ _, hx⟩
      simp only [Equiv.Perm.mul_apply, φ, ψ, ga_inv, ga_apply]
      by_cases hfA : f ∈ A
      · have h1 : σ (r f) = Equiv.boolNot := if_pos ⟨f, hfA, rfl⟩
        have h2 : κ (c (π f)) = Equiv.boolNot := if_pos ⟨f, hfA, rfl⟩
        have h3 := hAU f hfA
        have h4 : (Equiv.boolNot)⁻¹ j = !j := rfl
        simp only [h1, h4]
        cases j <;> simp [bl, ϖ, ϖ', h2, dbl, h3]
      · have h1 : σ (r f) = 1 := if_neg fun h => hfA (hAr f hfT h)
        have h2 : κ (c (π f)) = 1 := if_neg fun h => hfA (hAc f hfT h)
        have h3 : f ≠ g := by rintro rfl; exact hfA hgA
        simp only [h1, inv_one, Equiv.Perm.one_apply]
        cases j <;> simp [bl, ϖ, ϖ', h2, dbl, h3]
  have e3 := e1.symm.trans (key.trans e2)
  simp only [ϖ, ϖ', ↓reduceIte, Bool.false_eq_true] at e3
  linear_combination e3

/-! ### Ratio bounds -/

lemma swap_bound {q : F → ℕ} {R C} {π π' : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f)
    (hπ' : ∀ f, q (π' f) = q f) (hR : NV q R) (hC : NV q C) {t : F → ℂ} {ρ : ℝ} (hρ : ρ < 1)
    (ht : ∀ f, ‖t f‖ ≤ ρ) (D : Finset F) (hD : ∀ f ∉ D, π f = π' f) {M : ℕ} (hM : ∑ f ∈ D, q f ≤ M)
    (hρ0 : 0 ≤ ρ) :
    ‖Z q R C π t‖ ≤ (2/(1-ρ))^M * ‖Z q R C π' t‖ := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have a1 := (off_bounds hπ hR hC hρ ht D).1
  have a2 := (off_bounds hπ' hR hC hρ ht D).2
  have e : Z q R C π (off D t) = Z q R C π' (off D t) := Z_irrel hπ hπ' fun f hf =>
    hD f fun h => hf (by simp [off, h])
  rw [e] at a1
  set S := ∑ f ∈ D, q f
  have b1 : ‖Z q R C π' (off D t)‖ ≤ ‖Z q R C π' t‖ / (1-ρ)^S := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have b2 : (1:ℝ) ≤ 2/(1-ρ) := by rw [le_div_iff₀ h1ρ]; linarith
  calc _ ≤ 2^S * (‖Z q R C π' t‖ / (1-ρ)^S) := a1.trans (by gcongr)
    _ = (2/(1-ρ))^S * ‖Z q R C π' t‖ := by rw [div_pow]; ring
    _ ≤ _ := by gcongr

open MvPolynomial in
/-- polynomial in the base variables outside `B` -/
noncomputable def Zm (q : F → ℕ) (R C : (F → ℕ) → ℝ) (π : Equiv.Perm F) (B : Finset F) (τ : F → Equiv.Perm N) :
    MvPolynomial F ℂ :=
  Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun x => if x.1 ∈ B then 0 else X x.1)

lemma Zm_eval (q : F → ℕ) (R C) (π : Equiv.Perm F) (B : Finset F) (τ : F → Equiv.Perm N) (s : F → ℂ) :
    MvPolynomial.eval s (Zm q R C π B τ) =
      Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun x => off B s x.1) := by
  have := map_Z ((MvPolynomial.aeval s : MvPolynomial F ℂ →ₐ[ℂ] ℂ).restrictScalars ℝ) (qc N q) (Rc N R)
    (Rc N C) (cv π τ) (fun x => if x.1 ∈ B then 0 else MvPolynomial.X x.1)
  simp only [AlgHom.restrictScalars_apply, MvPolynomial.aeval_eq_eval] at this
  unfold Zm
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · congr 1
    funext x
    simp only [off]
    split_ifs <;> simp

lemma Zm_eval1 (q : F → ℕ) (R C) (π : Equiv.Perm F) (B : Finset F) (τ : F → Equiv.Perm N) (z : ℂ) :
    (MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial ℂ)) (Zm q R C π B τ)).eval z =
      Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun x => off B (fun _ => z) x.1) := by
  rw [← Zm_eval]
  have : (Polynomial.aeval z).comp (MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial ℂ)) :
      MvPolynomial F ℂ →ₐ[ℂ] Polynomial ℂ) = MvPolynomial.aeval (fun _ => z) := by
    ext e; simp
  have := DFunLike.congr_fun this (Zm q R C π B τ)
  simpa [MvPolynomial.aeval_eq_eval, Polynomial.coe_aeval_eq_eval] using this

end Cov
end LiftStep

end PartF

section PartG
open Finset

namespace LiftStep

/-- error factor -/
noncomputable def rat (t : ℝ) (M n : ℕ) : ℝ :=
  1 + ((2/(1-(1+t)/2))^M + 1) * (t/((1+t)/2))^(n+1)

lemma rat_ge {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (M n) : 1 ≤ rat t M n := by
  unfold rat
  have : 0 < 1-(1+t)/2 := by linarith
  have : 0 ≤ ((2/(1-(1+t)/2))^M + 1) * (t/((1+t)/2))^(n+1) := by positivity
  linarith

lemma rat_lim {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (M : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ n0, ∀ n ≥ n0, rat t M n ≤ 1 + e := by
  have h2 : 0 < 1-(1+t)/2 := by linarith
  set K := (2/(1-(1+t)/2))^M + 1
  have hK : 0 < K := by positivity
  set x := t/((1+t)/2)
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨n0, hn⟩ := exists_pow_lt_of_lt_one (div_pos he hK) hx1
  refine ⟨n0, fun n hn' => ?_⟩
  have : x^(n+1) ≤ x^n0 := pow_le_pow_of_le_one hx0.le hx1.le (by omega)
  have : K * x^(n+1) ≤ e := by
    calc _ ≤ K * (e/K) := by gcongr; linarith
      _ = e := by field_simp
  unfold rat; change 1 + K * x^(n+1) ≤ 1 + e; linarith

section Cov
variable {F : Type} [Fintype F] [DecidableEq F] {N : Type} [Fintype N] [DecidableEq N]
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

lemma off_norm {B : Finset F} {z : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (f : F) : ‖off B (fun _ => z) f‖ ≤ ρ := by
  unfold off; split_ifs
  · simpa using (norm_nonneg z).trans hz
  · exact hz

/-- One more far crossing costs a factor close to one. -/
theorem cross_step {q : F → ℕ} {R C} {r : F → V} {c : F → W} (lR : Loc r R) (lC : Loc c C)
    {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) (hR : NV q R) (hC : NV q C) (sR : Sup q R) (sC : Sup q C)
    {Q : ℕ} (hQ : ∀ f, q f ≤ Q) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    {U : Finset F} {g : F} {n : ℕ} (hU : ∀ u ∈ U, ¬ near r (c ∘ π) n g u) :
    Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl (insert g U))) (fun _ => t) ≤
      rat t (4*Q) n * Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl U)) (fun _ => t) := by
  set ρ := (1+t)/2 with hρd
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have htρ : t ≤ ρ := by simp only [ρ]; linarith
  set Y : Finset F → ℂ → ℂ := fun U z => Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl U)) (fun _ => z)
  set y : Finset F → ℝ := fun U => Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl U)) (fun _ => t)
  have ypos : ∀ U, 0 < y U := fun U => Z_pos sR.cover sC.cover (cv_q hπ _) (fun _ => h0.le) (fun _ => h1)
  have hYy : ∀ U, ‖Y U (t:ℂ)‖ = y U := fun U => by
    have : Y U (t:ℂ) = ((y U : ℝ) : ℂ) := (Z_ofReal _ _ _ _ _).symm
    rw [this, Complex.norm_real, Real.norm_of_nonneg (ypos U).le]
  have Yne : ∀ U z, ‖z‖ ≤ ρ → Y U z ≠ 0 := fun U z hz =>
    Z_ne (cv_q hπ _) hR.cover hC.cover fun _ => hz.trans_lt hρ1
  set pp : Finset F → Polynomial ℂ := fun U =>
    MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial ℂ)) (Zm q R C π ∅ (dbl U))
  have ppe : ∀ U z, (pp U).eval z = Y U z := fun U z => by
    simp only [pp, Zm_eval1, Y]; congr 1
  -- bound for matchings differing over `g`
  have hdiff : ∀ U U' : Finset F, (∀ f ≠ g, (f ∈ U ↔ f ∈ U')) → ∀ z, ‖z‖ ≤ ρ →
      ‖Y U z‖ ≤ (2/(1-ρ))^(2*Q) * ‖Y U' z‖ := by
    intro U U' h z hz
    refine swap_bound (cv_q hπ _) (cv_q hπ _) hR.cover hC.cover hρ1 (fun _ => hz)
      (({g} : Finset F) ×ˢ (univ : Finset Bool)) ?_ ?_ hρ0.le
    · rintro ⟨f, b⟩ hf
      have hf : f ≠ g := by rintro rfl; exact hf (mem_product.mpr ⟨mem_singleton_self _, mem_univ _⟩)
      simp [dbl, h f hf]
    · rw [sum_product]; simp [qc]; linarith [hQ g]
  have dv : (Polynomial.X : Polynomial ℂ)^(n+1) ∣ pp (insert g U) * pp ∅ - pp U * pp {g} := by
    have := order_of_small (Zm q R C π ∅ (dbl (insert g U)) * Zm q R C π ∅ (dbl ∅)
      - Zm q R C π ∅ (dbl U) * Zm q R C π ∅ (dbl {g})) (n+1) (fun s hs => by
        simp only [map_sub, map_mul, Zm_eval]
        rw [sub_eq_zero]
        have e : off (∅ : Finset F) s = s := by funext f; simp [off]
        rw [e]
        exact far_eq lR lC hπ hU (Nat.lt_succ_iff.mp hs))
    simpa only [map_sub, map_mul] using this
  have main := schwarz dv (K := (2/(1-ρ))^(4*Q)) hρ0 (by have : 0 < 1-ρ := by linarith
                                                         positivity)
    (fun z hz => by rw [Polynomial.eval_mul, ppe, ppe]; exact mul_ne_zero (Yne _ z hz) (Yne _ z hz))
    (fun z hz => by
      rw [Polynomial.eval_mul, Polynomial.eval_mul, ppe, ppe, ppe, ppe, norm_mul, norm_mul]
      have a1 := hdiff (insert g U) U (fun f hf => by simp [hf]) z hz
      have a2 := hdiff ∅ {g} (fun f hf => by simp [hf]) z hz
      have : 0 < 1-ρ := by linarith
      calc _ ≤ ((2/(1-ρ))^(2*Q) * ‖Y U z‖) * ((2/(1-ρ))^(2*Q) * ‖Y {g} z‖) := by gcongr
        _ = _ := by rw [show 4*Q = 2*Q+2*Q by ring, pow_add]; ring)
    h0.le htρ
  rw [Polynomial.eval_mul, Polynomial.eval_mul, ppe, ppe, ppe, ppe, norm_mul, norm_mul, hYy, hYy, hYy, hYy]
    at main
  have hone : y {g} ≤ y ∅ := by
    have c1 := cross_one hπ hR hC sR sC h0 h1 g
    have c2 : y ∅ = (Z q R C π (fun _ => t))^2 := by
      have := Z_block (N := Bool) q R C (fun _ => π) (fun _ => t)
      rw [Fintype.prod_bool, ← sq] at this
      rw [← this]; simp only [y]; congr 1
    rw [c2]; exact c1
  have hr := rat_ge h0 h1 (4*Q) n
  have : y (insert g U) * y ∅ ≤ (rat t (4*Q) n * y U) * y ∅ := by
    calc _ ≤ rat t (4*Q) n * (y U * y {g}) := main
      _ ≤ rat t (4*Q) n * (y U * y ∅) := by
        have := ypos U; gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right this (ypos ∅)

theorem cross_all {q : F → ℕ} {R C} {r : F → V} {c : F → W} (lR : Loc r R) (lC : Loc c C)
    {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) (hR : NV q R) (hC : NV q C) (sR : Sup q R) (sC : Sup q C)
    {Q : ℕ} (hQ : ∀ f, q f ≤ Q) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {n : ℕ} (U : Finset F)
    (hU : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ near r (c ∘ π) n u v) :
    Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl U)) (fun _ => t) ≤
      (rat t (4*Q) n)^U.card * (Z q R C π (fun _ => t))^2 := by
  induction U using Finset.induction_on with
  | empty =>
    have := Z_block (N := Bool) q R C (fun _ => π) (fun _ => t)
    rw [Fintype.prod_bool, ← sq] at this
    rw [card_empty, pow_zero, one_mul, ← this]
    apply le_of_eq; congr 1
  | insert g U hg ih =>
    have a1 := ih fun u hu v hv => hU u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)
    have a2 := cross_step lR lC hπ hR hC sR sC hQ h0 h1 (U := U) (g := g) (n := n)
      fun u hu => hU g (mem_insert_self _ _) u (mem_insert_of_mem hu) (by rintro rfl; exact hg hu)
    have hr := rat_ge h0 h1 (4*Q) n
    rw [card_insert_of_notMem hg, pow_succ']
    calc _ ≤ _ := a2
      _ ≤ rat t (4*Q) n * ((rat t (4*Q) n)^U.card * (Z q R C π (fun _ => t))^2) := by gcongr
      _ = _ := by ring

/-- Off `B`, every cover is trivial over small edge sets. -/
def Triv (r : F → V) (c : F → W) (π : Equiv.Perm F) (N : Type) (L : ℕ) (B : Finset F) : Prop :=
  ∀ T : Finset F, Disjoint T B → T.card ≤ L → ∀ τ : F → Equiv.Perm N,
    ∃ (g : V → Equiv.Perm N) (h : W → Equiv.Perm N), ∀ f ∈ T, g (r f) = h (c (π f)) * τ f

theorem thin_cover {q : F → ℕ} {R C} {r : F → V} {c : F → W} (lR : Loc r R) (lC : Loc c C)
    {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) (hR : NV q R) (hC : NV q C)
    {Q : ℕ} (hQ : ∀ f, q f ≤ Q) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {L : ℕ} {B : Finset F}
    (hB : Triv r c π N L B) :
    ∀ (m : ℕ) (τ : F → Equiv.Perm N), ∑ f, (τ f).support.card = m →
    ‖Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun x => off B (fun _ => (t:ℂ)) x.1)‖ ≤
      (rat t (2*Q) L)^m * ‖Z (qc N q) (Rc N R) (Rc N C) (cv π 1) (fun x => off B (fun _ => (t:ℂ)) x.1)‖ := by
  have hr := rat_ge h0 h1 (2*Q) L
  set ρ := (1+t)/2 with hρd
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have htρ : t ≤ ρ := by simp only [ρ]; linarith
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro τ hm
  by_cases h : ∃ f i, τ f i ≠ i
  swap
  · push Not at h
    have : τ = 1 := by funext f; ext i; exact h f i
    rw [this]
    have : 1 ≤ (rat t (2*Q) L)^m := one_le_pow₀ hr
    exact le_mul_of_one_le_left (norm_nonneg _) this
  obtain ⟨g, i, hi⟩ := h
  set τ' : F → Equiv.Perm N := Function.update τ g (Equiv.swap i (τ g i) * τ g)
  have hlt : ∑ f, (τ' f).support.card < m := by
    rw [← hm]
    refine sum_lt_sum (fun f _ => ?_) ⟨g, mem_univ _, ?_⟩
    · by_cases hf : f = g
      · subst hf; simp only [τ', Function.update_self]
        exact (Equiv.Perm.card_support_swap_mul hi).le
      · simp [τ', hf]
    · simp only [τ', Function.update_self]
      exact Equiv.Perm.card_support_swap_mul hi
  have hrec := ih _ hlt τ' rfl
  set Y : (F → Equiv.Perm N) → ℂ → ℂ := fun τ z =>
    Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun x => off B (fun _ => z) x.1)
  set pp : (F → Equiv.Perm N) → Polynomial ℂ := fun τ =>
    MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial ℂ)) (Zm q R C π B τ)
  have ppe : ∀ τ z, (pp τ).eval z = Y τ z := fun τ z => Zm_eval1 _ _ _ _ _ _ _
  have dv : (Polynomial.X : Polynomial ℂ)^(L+1) ∣ pp τ - pp τ' := by
    have := order_of_small (Zm q R C π B τ - Zm q R C π B τ') (L+1) (fun s hs => by
      simp only [map_sub, Zm_eval]
      rw [sub_eq_zero]
      have hT : ∀ τ : F → Equiv.Perm N,
          Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun x => off B s x.1) =
          Z (qc N q) (Rc N R) (Rc N C) (cv π 1) (fun x => off B s x.1) := by
        intro τ
        obtain ⟨g, h, hgh⟩ := hB (univ.filter fun f => off B s f ≠ 0) (by
          rw [disjoint_left]; intro f hf hfB; simp [off, hfB] at hf)
          (by
            refine le_trans (card_le_card ?_) (Nat.lt_succ_iff.mp hs)
            intro f hf
            rw [mem_filter] at hf ⊢
            refine ⟨mem_univ _, fun h0 => hf.2 ?_⟩
            simp [off, h0]) τ
        refine Z_cover_gauge lR lC hπ g h fun f hf => ?_
        rw [Pi.one_apply, one_mul]; exact hgh f (by simpa using hf)
      rw [hT τ, hT τ'])
    simpa only [map_sub] using this
  have main := schwarz dv (K := (2/(1-ρ))^(2*Q)) hρ0 (by have : 0 < 1-ρ := by linarith
                                                         positivity)
    (fun z hz => by
      rw [ppe]
      exact Z_ne (cv_q hπ _) hR.cover hC.cover fun x => (off_norm hz x.1).trans_lt hρ1)
    (fun z hz => by
      rw [ppe, ppe]
      refine swap_bound (cv_q hπ _) (cv_q hπ _) hR.cover hC.cover hρ1 (fun x => off_norm hz x.1)
        {(g, i), (g, (τ g).symm i)} ?_ ?_ hρ0.le
      · rintro ⟨f, j⟩ hf
        by_cases hfg : f = g
        · subst hfg
          simp only [mem_insert, Prod.mk.injEq, true_and, mem_singleton, not_or] at hf
          simp only [cv_apply, τ', Function.update_self, Equiv.Perm.mul_apply, Prod.mk.injEq, true_and]
          rw [Equiv.swap_apply_of_ne_of_ne]
          · intro h; exact hf.2 (by rw [← h]; simp)
          · intro h; exact hf.1 ((τ f).injective h)
        · simp [τ', hfg]
      · refine (sum_le_card_nsmul _ _ Q fun x _ => hQ x.1).trans ?_
        rw [smul_eq_mul]; gcongr; exact card_le_two)
    h0.le htρ
  rw [ppe, ppe] at main
  have hmain : ‖Y τ t‖ ≤ rat t (2*Q) L * ‖Y τ' t‖ := main
  calc ‖Y τ t‖ ≤ rat t (2*Q) L * ((rat t (2*Q) L)^(∑ f, (τ' f).support.card) * ‖Y 1 t‖) := by
        refine hmain.trans ?_; gcongr
    _ = (rat t (2*Q) L)^(∑ f, (τ' f).support.card + 1) * ‖Y 1 t‖ := by rw [pow_succ]; ring
    _ ≤ _ := by gcongr; exact hlt

theorem thin_final {q : F → ℕ} {R C} {r : F → V} {c : F → W} (lR : Loc r R) (lC : Loc c C)
    {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) (hR : NV q R) (hC : NV q C) (sR : Sup q R) (sC : Sup q C)
    {Q : ℕ} (hQ : ∀ f, q f ≤ Q) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {L : ℕ} {B : Finset F}
    (hB : Triv r c π N L B) (τ : F → Equiv.Perm N) :
    Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun _ => t) ≤
      (2/(1-t))^(Q * B.card * Fintype.card N) * (rat t (2*Q) L)^(Fintype.card F * Fintype.card N)
        * (Z q R C π (fun _ => t))^(Fintype.card N) := by
  set n := Fintype.card N
  have hr := rat_ge h0 h1 (2*Q) L
  have h1t : 0 < 1 - t := by linarith
  have nt : ‖(t:ℂ)‖ ≤ t := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
  -- real to complex
  have rc : ∀ {G : Type} [Fintype G] [DecidableEq G] (q : G → ℕ) (R C : (G → ℕ) → ℝ) (π : Equiv.Perm G),
      Sup q R → Sup q C → (∀ f, q (π f) = q f) →
      ‖Z q R C π (fun _ => (t:ℂ))‖ = Z q R C π (fun _ => t) := by
    intro G _ _ q R C π a b c
    have : Z q R C π (fun _ => (t:ℂ)) = ((Z q R C π (fun _ => t) : ℝ) : ℂ) := (Z_ofReal _ _ _ _ _).symm
    rw [this, Complex.norm_real, Real.norm_of_nonneg (Z_pos a b c (fun _ => h0.le) (fun _ => h1)).le]
  have s1 := (off_bounds (cv_q hπ τ) hR.cover hC.cover h1 (fun _ => nt) (B ×ˢ (univ : Finset N))).1
  rw [rc _ _ _ _ sR.cover sC.cover (cv_q hπ τ)] at s1
  have e1 : off (B ×ˢ (univ : Finset N)) (fun _ => (t:ℂ)) = fun x => off B (fun _ => (t:ℂ)) x.1 := by
    funext x; simp [off]
  rw [e1] at s1
  have s2 := thin_cover lR lC hπ hR hC hQ h0 h1 hB _ τ rfl
  have hsup : ∑ f, (τ f).support.card ≤ Fintype.card F * n := by
    refine (sum_le_card_nsmul _ _ n fun f _ => card_le_univ _).trans ?_
    simp
  have s3 : Z (qc N q) (Rc N R) (Rc N C) (cv π 1) (fun x => off B (fun _ => (t:ℂ)) x.1)
      = (Z q R C π (off B fun _ => (t:ℂ)))^n := by
    have := Z_block (N := N) q R C (fun _ => π) (fun x => off B (fun _ => (t:ℂ)) x.1)
    refine Eq.trans ?_ (this.trans ?_)
    · congr 1
    · change ∏ _i : N, Z q R C π (off B fun _ => (t:ℂ)) = _
      rw [prod_const, card_univ]
  rw [s3, norm_pow] at s2
  have s4 := (off_bounds hπ hR hC h1 (fun _ => nt) B).2
  rw [rc _ _ _ _ sR sC hπ] at s4
  have hS1 : ∑ x ∈ B ×ˢ (univ : Finset N), qc N q x ≤ Q * B.card * n := by
    refine (sum_le_card_nsmul _ _ Q fun x _ => hQ x.1).trans ?_
    rw [card_product, card_univ, smul_eq_mul]; apply le_of_eq; ring
  have hS2 : ∑ f ∈ B, q f ≤ Q * B.card := by
    refine (sum_le_card_nsmul _ _ Q fun x _ => hQ x).trans ?_
    rw [smul_eq_mul, mul_comm]
  set X := ‖Z q R C π (off B fun _ => (t:ℂ))‖
  have hX : X ≤ Z q R C π (fun _ => t) / (1-t)^(Q*B.card) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_trans ?_ s4
    gcongr ?_ * _
    exact pow_le_pow_of_le_one h1t.le (by linarith) hS2
  have hzp := Z_pos sR sC hπ (t := fun _ => t) (fun _ => h0.le) (fun _ => h1)
  calc _ ≤ 2^(∑ x ∈ B ×ˢ (univ : Finset N), qc N q x) *
        ((rat t (2*Q) L)^(∑ f, (τ f).support.card) * X^n) := s1.trans (by gcongr)
    _ ≤ 2^(Q * B.card * n) * ((rat t (2*Q) L)^(Fintype.card F * n) *
        (Z q R C π (fun _ => t) / (1-t)^(Q*B.card))^n) := by
          gcongr; norm_num
    _ = _ := by
          rw [div_pow, div_pow, ← pow_mul]; ring

end Cov
end LiftStep

end PartG

section PartH
open Finset

namespace LiftStep

section Graph
variable {F : Type} [Fintype F] [DecidableEq F]
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Closed walks of length `2(j+1)`. -/
def Cl (r : F → V) (c : F → W) (j : ℕ) : Finset ((Fin (j+1) → F) × (Fin (j+1) → F)) :=
  univ.filter fun w => ∀ i, c (w.1 i) = c (w.2 i) ∧ r (w.2 i) = r (w.1 (i+1))

/-- crossing parity -/
def par (U : Finset F) {j : ℕ} (w : (Fin (j+1) → F) × (Fin (j+1) → F)) : ZMod 2 :=
  ∑ i, ((if w.1 i ∈ U then 1 else 0) + if w.2 i ∈ U then 1 else 0)

/-- number of short closed walks -/
def cnt (r : F → V) (c : F → W) (L : ℕ) : ℕ := ∑ j ∈ range L, (Cl r c j).card

/-- edges crossed oddly by a short closed walk -/
def bad (r : F → V) (c : F → W) (L : ℕ) : Finset F :=
  univ.filter fun f => ∃ j ∈ range L, ∃ w ∈ Cl r c j, par {f} w = 1

lemma cover_walks (r : F → V) (c : F → W) (π : Equiv.Perm F) (U : Finset F) (j : ℕ) :
    (Cl (fun x : F × Bool => (r x.1, x.2)) (fun x : F × Bool => (c (π x.1), dbl U x.1 x.2)) j).card
      ≤ 2 * ((Cl r (c ∘ π) j).filter fun w => par U w = 0).card := by
  set β : Bool → ZMod 2 := fun b => if b then 1 else 0
  have hβ : Function.Injective β := by decide
  have hd : ∀ f b, β (dbl U f b) = β b + if f ∈ U then 1 else 0 := by
    intro f b; unfold dbl; split_ifs <;> cases b <;> simp [β] <;> decide
  have e2 : 2 * ((Cl r (c ∘ π) j).filter fun w => par U w = 0).card
      = (((Cl r (c ∘ π) j).filter fun w => par U w = 0) ×ˢ (univ : Finset Bool)).card := by
    rw [card_product, card_univ, Fintype.card_bool, mul_comm]
  rw [e2]
  have fac : ∀ w ∈ Cl (fun x : F × Bool => (r x.1, x.2))
      (fun x : F × Bool => (c (π x.1), dbl U x.1 x.2)) j, ∀ i,
      c (π (w.1 i).1) = c (π (w.2 i).1) ∧ r (w.2 i).1 = r (w.1 (i+1)).1 ∧
      (w.2 i).2 = (w.1 (i+1)).2 ∧
      β (w.1 (i+1)).2 = β (w.1 i).2 + ((if (w.1 i).1 ∈ U then 1 else 0) + if (w.2 i).1 ∈ U then 1 else 0) := by
    intro w hw i
    have := (mem_filter.mp hw).2 i
    simp only [Prod.mk.injEq] at this
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := this
    refine ⟨h1, h3, h4, ?_⟩
    have e := congrArg β h2
    rw [hd, hd, h4] at e
    have two : ∀ x : ZMod 2, x + x = 0 := by decide
    linear_combination -e - two (if (w.2 i).1 ∈ U then 1 else 0)
  refine card_le_card_of_injOn
    (fun w => ((fun i => (w.1 i).1, fun i => (w.2 i).1), (w.1 0).2)) ?_ ?_
  · intro w hw
    have hf := fac w hw
    simp only [coe_product, Set.mem_prod, coe_filter, Set.mem_setOf_eq, coe_univ, Set.mem_univ, and_true]
    refine ⟨mem_filter.mpr ⟨mem_univ _, fun i => ⟨(hf i).1, (hf i).2.1⟩⟩, ?_⟩
    unfold par
    have : ∀ i, ((if (w.1 i).1 ∈ U then (1 : ZMod 2) else 0) + if (w.2 i).1 ∈ U then 1 else 0)
        = β (w.1 (i+1)).2 - β (w.1 i).2 := fun i => by rw [(hf i).2.2.2]; ring
    simp only [this, sum_sub_distrib]
    rw [sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin (j+1))) (fun i => β (w.1 i).2)
  · intro w hw w' hw' h
    have hf := fac w hw
    have hf' := fac w' hw'
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1 := fun i => congrFun h1 i
    have h2 := fun i => congrFun h2 i
    have key : ∀ n : ℕ, ∀ hn : n < j+1, (w.1 ⟨n, hn⟩).2 = (w'.1 ⟨n, hn⟩).2 := by
      intro n
      induction n with
      | zero => intro _; exact h3
      | succ n ih =>
        intro hn
        have e : (⟨n+1, hn⟩ : Fin (j+1)) = ⟨n, by omega⟩ + 1 := by
          ext; rw [Fin.val_add_one_of_lt]; rw [Fin.lt_def]; simp; omega
        rw [e]
        apply hβ
        rw [(hf _).2.2.2, (hf' _).2.2.2, ih (by omega)]
        have a1 := h1 ⟨n, by omega⟩
        have a2 := h2 ⟨n, by omega⟩
        rw [a1, a2]
    refine Prod.ext (funext fun i => Prod.ext (h1 i) (key i.1 i.2))
      (funext fun i => Prod.ext (h2 i) ?_)
    rw [(hf i).2.2.1, (hf' i).2.2.1]; exact key _ _

lemma near_trans {r : F → V} {c : F → W} {n m : ℕ} {x y z : F} (h : near r c n x y)
    (h' : near r c m y z) : near r c (n+m) x z := by
  obtain ⟨p, p0, pn, hp⟩ := h
  obtain ⟨p', p0', pn', hp'⟩ := h'
  refine ⟨fun i => if i ≤ n then p i else p' (i-n), by simpa using p0, ?_, ?_⟩
  · by_cases h : m = 0
    · subst h; simp; rw [pn, ← p0', pn']
    · simp [h, pn']
  · intro i hi
    beta_reduce
    rcases lt_trichotomy i n with h | h | h
    · rw [if_pos h.le, if_pos (show i+1 ≤ n from h)]; exact hp i h
    · subst h
      rw [if_pos le_rfl, if_neg (by omega), pn, ← p0', show i+1-i = 0+1 by omega]
      exact hp' 0 (by omega)
    · rw [if_neg (by omega), if_neg (by omega), show i+1-n = (i-n)+1 by omega]
      exact hp' _ (by omega)

lemma walk_near {r : F → V} {c : F → W} {j : ℕ} {w} (hw : w ∈ Cl r c j) :
    ∀ n : ℕ, ∀ hn : n < j+1, near r c (2*n) (w.1 0) (w.1 ⟨n, hn⟩) ∧ near r c (2*n+1) (w.1 0) (w.2 ⟨n, hn⟩) := by
  have hw := (mem_filter.mp hw).2
  have one : ∀ x y, adj r c x y → near r c 1 x y := fun x y h =>
    ⟨fun i => if i = 0 then x else y, rfl, rfl, fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using h⟩
  intro n
  induction n with
  | zero =>
    intro hn
    exact ⟨⟨fun _ => w.1 0, rfl, rfl, by simp⟩, one _ _ (Or.inr (hw 0).1)⟩
  | succ n ih =>
    intro hn
    have e : (⟨n+1, hn⟩ : Fin (j+1)) = ⟨n, by omega⟩ + 1 := by
      ext; rw [Fin.val_add_one_of_lt]; rw [Fin.lt_def]; simp; omega
    have a1 : near r c (2*(n+1)) (w.1 0) (w.1 ⟨n+1, hn⟩) := by
      have := near_trans (ih (by omega)).2 (one _ (w.1 ⟨n+1, hn⟩) (Or.inl (by rw [e]; exact (hw _).2)))
      exact this
    exact ⟨a1, near_trans a1 (one _ _ (Or.inr (hw _).1))⟩

lemma walk_near' {r : F → V} {c : F → W} {L j : ℕ} (hj : j < L) {w} (hw : w ∈ Cl r c j) {x y : F}
    (hx : (∃ i, w.1 i = x) ∨ ∃ i, w.2 i = x) (hy : (∃ i, w.1 i = y) ∨ ∃ i, w.2 i = y) :
    near r c (4*L) x y := by
  have : ∀ x, ((∃ i, w.1 i = x) ∨ ∃ i, w.2 i = x) → near r c (2*L) (w.1 0) x := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact near_mono (by have := i.2; omega) (walk_near hw i.1 i.2).1
    · exact near_mono (by have := i.2; omega) (walk_near hw i.1 i.2).2
  exact near_mono (by omega) (near_trans (near_symm (this x hx)) (this y hy))

lemma par_ne {U : Finset F} {j : ℕ} {w : (Fin (j+1) → F) × (Fin (j+1) → F)} (h : par U w ≠ 0) :
    ∃ u ∈ U, (∃ i, w.1 i = u) ∨ ∃ i, w.2 i = u := by
  by_contra hc
  push Not at hc
  apply h
  unfold par
  refine sum_eq_zero fun i _ => ?_
  rw [if_neg fun h => (hc _ h).1 i rfl, if_neg fun h => (hc _ h).2 i rfl, add_zero]

/-- crossing far apart bad edges destroys many closed walks -/
theorem cnt_dbl (r : F → V) (c : F → W) (π : Equiv.Perm F) (L : ℕ) (U : Finset F)
    (hU : U ⊆ bad r (c ∘ π) L) (hf : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ near r (c ∘ π) (4*L) u v) :
    cnt (fun x : F × Bool => (r x.1, x.2)) (fun x : F × Bool => (c (π x.1), dbl U x.1 x.2)) L + 2 * U.card
      ≤ 2 * cnt r (c ∘ π) L := by
  classical
  have h1 : U.card ≤ ∑ j ∈ range L, ((Cl r (c ∘ π) j).filter fun w => ¬ par U w = 0).card := by
    rw [← card_sigma (range L) (fun j => (Cl r (c ∘ π) j).filter fun w => ¬ par U w = 0)]
    have ch : ∀ u ∈ U, ∃ j ∈ range L, ∃ w ∈ Cl r (c ∘ π) j, par {u} w = 1 := fun u hu =>
      (mem_filter.mp (hU hu)).2
    choose! J hJ w' hw' hp' using ch
    have mem1 : ∀ u ∈ U, (∃ i, (w' u).1 i = u) ∨ ∃ i, (w' u).2 i = u := by
      intro u hu
      obtain ⟨x, hx, h⟩ := par_ne (U := {u}) (w := w' u) (by rw [hp' u hu]; decide)
      rw [mem_singleton] at hx; rwa [hx] at h
    refine card_le_card_of_injOn (fun u => ⟨J u, w' u⟩) ?_ ?_
    · intro u hu
      have hu : u ∈ U := hu
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe]
      refine ⟨hJ u hu, mem_filter.mpr ⟨hw' u hu, ?_⟩⟩
      have : par U (w' u) = par {u} (w' u) := by
        have m : ∀ x, ((∃ i, (w' u).1 i = x) ∨ ∃ i, (w' u).2 i = x) → (x ∈ U ↔ x ∈ ({u} : Finset F)) := by
          intro x hx
          rw [mem_singleton]
          constructor
          · intro hxU
            by_contra hne
            exact hf u hu x hxU (Ne.symm hne)
              (walk_near' (mem_range.mp (hJ u hu)) (hw' u hu) (mem1 u hu) hx)
          · rintro rfl; exact hu
        unfold par
        refine sum_congr rfl fun i _ => ?_
        simp only [m _ (Or.inl ⟨i, rfl⟩), m _ (Or.inr ⟨i, rfl⟩)]
      rw [this, hp' u hu]; decide
    · intro u hu v hv h
      have hu : u ∈ U := hu
      have hv : v ∈ U := hv
      by_contra hne
      set App : (Σ j : ℕ, (Fin (j+1) → F) × (Fin (j+1) → F)) → F → Prop :=
        fun s x => (∃ i, s.2.1 i = x) ∨ ∃ i, s.2.2 i = x
      have a1 : App ⟨J u, w' u⟩ v := by
        have : App ⟨J v, w' v⟩ v := mem1 v hv
        have h : (⟨J u, w' u⟩ : Σ j : ℕ, (Fin (j+1) → F) × (Fin (j+1) → F)) = ⟨J v, w' v⟩ := h
        rwa [h]
      exact hf u hu v hv hne (walk_near' (mem_range.mp (hJ u hu)) (hw' u hu) (mem1 u hu) a1)
  unfold cnt
  have h2 : ∀ j ∈ range L, (Cl (fun x : F × Bool => (r x.1, x.2))
      (fun x : F × Bool => (c (π x.1), dbl U x.1 x.2)) j).card
      ≤ 2 * ((Cl r (c ∘ π) j).filter fun w => par U w = 0).card := fun j _ => cover_walks r c π U j
  have h3 : ∑ j ∈ range L, (Cl r (c ∘ π) j).card
      = ∑ j ∈ range L, ((Cl r (c ∘ π) j).filter fun w => par U w = 0).card
        + ∑ j ∈ range L, ((Cl r (c ∘ π) j).filter fun w => ¬ par U w = 0).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => (card_filter_add_card_filter_not _).symm
  have h4 := sum_le_sum h2
  rw [← mul_sum] at h4
  omega

/-- Far apart subsets are large. -/
lemma exists_far (r : F → V) (c : F → W) {Δ : ℕ} (hr : ∀ v, (univ.filter fun f => r f = v).card ≤ Δ)
    (hc : ∀ v, (univ.filter fun f => c f = v).card ≤ Δ) (n : ℕ) (B : Finset F) :
    ∃ U ⊆ B, (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ near r c n u v) ∧ B.card ≤ U.card * (2*Δ)^n := by
  classical
  obtain ⟨U, hU, hmax⟩ := exists_max_image
    (B.powerset.filter fun U => ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ near r c n u v) card ⟨∅, by simp⟩
  rw [mem_filter, mem_powerset] at hU
  refine ⟨U, hU.1, hU.2, ?_⟩
  have : B ⊆ U.biUnion fun u => univ.filter fun y => near r c n u y := by
    intro b hb
    rw [mem_biUnion]
    by_cases hbU : b ∈ U
    · exact ⟨b, hbU, mem_filter.mpr ⟨mem_univ _, ⟨fun _ => b, rfl, rfl, fun _ _ => Or.inl rfl⟩⟩⟩
    by_contra hcon
    push Not at hcon
    have hcon : ∀ u ∈ U, ¬ near r c n u b := fun u hu h => hcon u hu (mem_filter.mpr ⟨mem_univ _, h⟩)
    have := hmax (insert b U) (by
      rw [mem_filter, mem_powerset]
      refine ⟨insert_subset hb hU.1, ?_⟩
      intro u hu v hv huv
      rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
      · exact absurd rfl huv
      · exact fun h => hcon v hv' (near_symm h)
      · exact hcon u hu'
      · exact hU.2 u hu' v hv' huv)
    rw [card_insert_of_notMem hbU] at this; omega
  exact (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ fun u _ => near_card hr hc u n)

/-- Away from bad edges covers are trivial on small sets. -/
theorem triv_of_bad (r : F → V) (c : F → W) (π : Equiv.Perm F) (N : Type) [Fintype N] [DecidableEq N]
    (L : ℕ) : Triv r c π N L (bad r (c ∘ π) L) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _ τ; exact ⟨1, 1, by simp⟩
  | insert f T hfT ih =>
    intro hd hcard τ
    rw [card_insert_of_notMem hfT] at hcard
    rw [disjoint_insert_left] at hd
    obtain ⟨g, h, hgh⟩ := ih hd.2 (by omega) τ
    set step : V → V → Prop := fun v v' => ∃ x ∈ T, ∃ y ∈ T, r x = v ∧ c (π x) = c (π y) ∧ r y = v'
    set A : Set V := {v | Relation.ReflTransGen step (r f) v}
    set A' : Set W := {w | ∃ x ∈ T, r x ∈ A ∧ c (π x) = w}
    have hf' : c (π f) ∉ A' := by
      rintro ⟨x, hxT, hxA, hxf⟩
      obtain ⟨n, hn, p, p0, pn, hp⟩ := chain_short step (T.image r)
        (fun a b ⟨_, _, y, hy, _, _, h⟩ => mem_image.mpr ⟨y, hy, h⟩) hxA
      have hn : n ≤ T.card := hn.trans card_image_le
      haveI : Nonempty F := ⟨f⟩
      choose! X hX Y hY h1 h2 h3 using hp
      apply hd.1
      refine mem_filter.mpr ⟨mem_univ _, n, mem_range.mpr (by omega),
        (fun i => if i.1 < n then X i.1 else x, fun i => if i.1 < n then Y i.1 else f), ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
        by_cases hi : i.1 < n
        · have e : (i+1).1 = i.1+1 := by
            rw [Fin.val_add_one_of_lt]; rw [Fin.lt_def]; simpa using hi
          simp only [hi, ↓reduceIte, Function.comp, e]
          refine ⟨h2 _ hi, ?_⟩
          split_ifs with h4
          · rw [h3 _ hi, h1 _ h4]
          · rw [h3 _ hi, show i.1+1 = n by have := i.2; omega, pn]
        · have e0 : i = Fin.last n := by ext; have := i.2; simp; omega
          have e : i + 1 = 0 := by rw [e0]; simp
          simp only [hi, ↓reduceIte, Function.comp, e, Fin.val_zero]
          refine ⟨hxf, ?_⟩
          split_ifs with h4
          · rw [h1 _ h4, p0]
          · rw [← p0, ← pn, show n = 0 by omega]
      · unfold par
        have hxf' : x ≠ f := by rintro rfl; exact hfT hxT
        rw [sum_eq_single (Fin.last n)]
        · simp [hxf']
        · intro i _ hi
          have hi : i.1 < n := by
            have := i.2
            rcases Nat.lt_or_ge i.1 n with h | h
            · exact h
            · exact absurd (by ext; simp; omega) hi
          have a1 : X i.1 ≠ f := by intro h; exact hfT (h ▸ hX _ hi)
          have a2 : Y i.1 ≠ f := by intro h; exact hfT (h ▸ hY _ hi)
          simp [hi, a1, a2]
        · simp
    set κ := h (c (π f)) * τ f * (g (r f))⁻¹
    refine ⟨fun v => if v ∈ A then κ * g v else g v, fun w => if w ∈ A' then κ * h w else h w, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · have : r x ∈ A := Relation.ReflTransGen.refl
      simp only [this, hf', ↓reduceIte, κ]; group
    · by_cases hxA : r x ∈ A
      · have : c (π x) ∈ A' := ⟨x, hx, hxA, rfl⟩
        simp only [hxA, this, ↓reduceIte, hgh x hx, mul_assoc]
      · have : c (π x) ∉ A' := by
          rintro ⟨y, hy, hyA, hyx⟩
          exact hxA (Relation.ReflTransGen.tail hyA ⟨y, hy, x, hx, rfl, hyx, rfl⟩)
        simp only [hxA, this, ↓reduceIte, hgh x hx]

end Graph
end LiftStep

end PartH

section PartI
open Finset

namespace LiftStep

/-- A finite bipartite system, with parameters bounding its local complexity. `m` is its size. -/
structure Sys (a Q Δ : ℕ) (κ : ℝ) : Type 1 where
  F : Type
  V : Type
  W : Type
  [iF : Fintype F]
  [dF : DecidableEq F]
  [iV : Fintype V]
  [dV : DecidableEq V]
  [iW : Fintype W]
  [dW : DecidableEq W]
  q : F → ℕ
  R : (F → ℕ) → ℝ
  C : (F → ℕ) → ℝ
  r : F → V
  c : F → W
  π : Equiv.Perm F
  m : ℕ
  hm : 0 < m
  hF : Fintype.card F ≤ a * m
  hQ : ∀ f, q f ≤ Q
  hr : ∀ v, (univ.filter fun f => r f = v).card ≤ Δ
  hc : ∀ v, (univ.filter fun f => c (π f) = v).card ≤ Δ
  hπ : ∀ f, q (π f) = q f
  lR : Loc r R
  lC : Loc c C
  nR : NV q R
  nC : NV q C
  sR : Sup q R
  sC : Sup q C
  z0 : κ ^ m ≤ Z q R C π (fun _ => (0:ℝ))

instance {a Q Δ : ℕ} {κ : ℝ} (S : Sys a Q Δ κ) : Fintype S.F := S.iF
instance {a Q Δ : ℕ} {κ : ℝ} (S : Sys a Q Δ κ) : DecidableEq S.F := S.dF
instance {a Q Δ : ℕ} {κ : ℝ} (S : Sys a Q Δ κ) : Fintype S.V := S.iV
instance {a Q Δ : ℕ} {κ : ℝ} (S : Sys a Q Δ κ) : DecidableEq S.V := S.dV
instance {a Q Δ : ℕ} {κ : ℝ} (S : Sys a Q Δ κ) : Fintype S.W := S.iW
instance {a Q Δ : ℕ} {κ : ℝ} (S : Sys a Q Δ κ) : DecidableEq S.W := S.dW

variable {a Q Δ : ℕ} {κ : ℝ}

/-- partition function at uniform noise -/
noncomputable def Sys.Zt (S : Sys a Q Δ κ) (t : ℝ) : ℝ := Z S.q S.R S.C S.π (fun _ => t)

lemma Sys.Zt_pos (S : Sys a Q Δ κ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : 0 < S.Zt t :=
  Z_pos S.sR S.sC S.hπ (fun _ => h0) (fun _ => h1)

/-- covers -/
def Sys.cov (S : Sys a Q Δ κ) (hκ : 0 < κ) (N : Type) [Fintype N] [DecidableEq N] [Nonempty N]
    (τ : S.F → Equiv.Perm N) : Sys a Q Δ κ where
  F := S.F × N
  V := S.V × N
  W := S.W × N
  q := qc N S.q
  R := Rc N S.R
  C := Rc N S.C
  r := fun x => (S.r x.1, x.2)
  c := fun x => (S.c x.1, x.2)
  π := cv S.π τ
  m := S.m * Fintype.card N
  hm := Nat.mul_pos S.hm Fintype.card_pos
  hF := by rw [Fintype.card_prod, ← mul_assoc]; exact Nat.mul_le_mul_right _ S.hF
  hQ := fun x => S.hQ x.1
  hr := by
    rintro ⟨v, i⟩
    refine (card_le_card_of_injOn Prod.fst ?_ ?_).trans (S.hr v)
    · rintro ⟨f, j⟩ h; simp at h ⊢; exact h.1
    · rintro ⟨f, j⟩ h ⟨f', j'⟩ h' e; simp at h h' e ⊢; exact ⟨e, h.2.trans h'.2.symm⟩
  hc := by
    rintro ⟨v, i⟩
    refine (card_le_card_of_injOn Prod.fst ?_ ?_).trans (S.hc v)
    · rintro ⟨f, j⟩ h; simp at h ⊢; exact h.1
    · rintro ⟨f, j⟩ h ⟨f', j'⟩ h' e
      simp at h h' e ⊢; subst e
      exact ⟨rfl, (τ f).injective (h.2.trans h'.2.symm)⟩
  hπ := cv_q S.hπ τ
  lR := S.lR.cover
  lC := S.lC.cover
  nR := S.nR.cover
  nC := S.nC.cover
  sR := S.sR.cover
  sC := S.sC.cover
  z0 := by
    have e1 : Z (qc N S.q) (Rc N S.R) (Rc N S.C) (cv S.π τ) (fun _ => (0:ℝ))
        = (Z S.q S.R S.C S.π (fun _ => (0:ℝ)))^(Fintype.card N) := by
      have h2 := Z_block (N := N) S.q S.R S.C (fun _ => S.π) (fun _ => (0:ℝ))
      rw [prod_const, card_univ] at h2
      rw [← h2]
      apply Complex.ofReal_injective
      rw [Z_ofReal, Z_ofReal]
      exact Z_irrel (π' := bl fun _ => S.π) (cv_q S.hπ τ) (fun x => S.hπ x.1) fun x hx => absurd (by simp) hx
    rw [e1, pow_mul]
    exact pow_le_pow_left₀ (pow_pos hκ _).le S.z0 _

/-- bad edges of a system -/
def Sys.Bad (S : Sys a Q Δ κ) (L : ℕ) : Finset S.F := bad S.r (S.c ∘ S.π) L

/-- closed walk count -/
def Sys.Cnt (S : Sys a Q Δ κ) (L : ℕ) : ℕ := cnt S.r (S.c ∘ S.π) L

theorem exists_thin (hκ : 0 < κ) (P : Sys a Q Δ κ → Prop)
    (hP : ∀ (S : Sys a Q Δ κ) (τ : S.F → Equiv.Perm Bool), P S → P (S.cov hκ Bool τ))
    (G : Sys a Q Δ κ) (hG : P G) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (L : ℕ) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) :
    ∃ H : Sys a Q Δ κ, P H ∧
      Real.log (H.Zt t) / H.m ≤ (Real.log (G.Zt t) + δ * G.Cnt L) / G.m ∧
      ((H.Bad L).card : ℝ) ≤ η * H.m := by
  set Φ : Sys a Q Δ κ → ℝ := fun S => (Real.log (S.Zt t) + δ * S.Cnt L) / S.m
  obtain ⟨n0, hn0⟩ := rat_lim h0 h1 (4*Q) hδ
  set n := max n0 (4*L)
  have hrat : Real.log (rat t (4*Q) n) ≤ δ := by
    have := hn0 n (le_max_left _ _)
    have h2 := rat_ge h0 h1 (4*Q) n
    have h3 := Real.log_le_sub_one_of_pos (show 0 < rat t (4*Q) n by linarith)
    linarith
  have h1t : 0 < 1 - t := by linarith
  -- lower bound
  have low : ∀ S : Sys a Q Δ κ, Q * a * Real.log (1-t) + Real.log κ ≤ Φ S := by
    intro S
    have hm : (0:ℝ) < S.m := by exact_mod_cast S.hm
    have h2 := (off_bounds S.hπ S.nR S.nC h1 (t := fun _ => (t:ℂ))
      (fun _ => by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]) univ).2
    have e1 : off (univ : Finset S.F) (fun _ => (t:ℂ)) = fun _ => ((0:ℝ):ℂ) := by funext f; simp [off]
    rw [e1, ← Z_ofReal, ← Z_ofReal, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ Z S.q S.R S.C S.π (fun _ => t) from (S.Zt_pos h0.le h1).le),
      Real.norm_of_nonneg (Z_pos S.sR S.sC S.hπ (fun _ => le_rfl) (fun _ => zero_lt_one)).le] at h2
    have h3 : (1-t)^(Q*(a*S.m)) * κ^S.m ≤ S.Zt t := by
      refine le_trans ?_ h2
      gcongr ?_ * ?_
      · apply pow_le_pow_of_le_one h1t.le (by linarith)
        refine (sum_le_card_nsmul _ _ Q fun x _ => S.hQ x).trans ?_
        rw [smul_eq_mul, mul_comm, card_univ]; exact Nat.mul_le_mul_left _ S.hF
      · exact S.z0
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h4
    push_cast at h4
    simp only [Φ]
    rw [le_div_iff₀ hm]
    have : 0 ≤ δ * S.Cnt L := by positivity
    nlinarith
  set X : Set ℝ := {x | ∃ S, P S ∧ Φ S ≤ Φ G ∧ Φ S = x}
  have hXne : X.Nonempty := ⟨Φ G, G, hG, le_rfl, rfl⟩
  have hXb : BddBelow X := ⟨_, by rintro x ⟨S, _, _, rfl⟩; exact low S⟩
  set D : ℝ := ((2*Δ)^n : ℕ) + 1
  have hD : 0 < D := by positivity
  obtain ⟨x, ⟨H, hPH, hHG, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hXne
    (show sInf X < sInf X + η * δ / (2*D) by have : 0 < η * δ / (2*D) := by positivity
                                             linarith)
  have hm : (0:ℝ) < H.m := by exact_mod_cast H.hm
  refine ⟨H, hPH, le_trans ?_ hHG, ?_⟩
  · simp only [Φ]; gcongr
    have : 0 ≤ δ * H.Cnt L := by positivity
    linarith
  obtain ⟨U, hUB, hUf, hUc⟩ := exists_far H.r (H.c ∘ H.π) H.hr H.hc n (H.Bad L)
  set H' := H.cov hκ Bool (dbl U)
  have c1 := cross_all H.lR H.lC H.hπ H.nR H.nC H.sR H.sC H.hQ h0 h1 U hUf
  have c1' : H'.Zt t ≤ (rat t (4*Q) n)^U.card * (H.Zt t)^2 := c1
  have c2 := cnt_dbl H.r H.c H.π L U hUB fun u hu v hv huv h =>
    hUf u hu v hv huv (near_mono (le_max_right _ _) h)
  have c2' : H'.Cnt L + 2 * U.card ≤ 2 * H.Cnt L := c2
  have c2'' : (H'.Cnt L : ℝ) + 2 * U.card ≤ 2 * H.Cnt L := by exact_mod_cast c2'
  have hZ := H.Zt_pos h0.le h1
  have hZ' := H'.Zt_pos h0.le h1
  have hrp : 0 < rat t (4*Q) n := by have := rat_ge h0 h1 (4*Q) n; linarith
  have c3 := Real.log_le_log hZ' c1'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at c3
  push_cast at c3
  have hm' : (H'.m : ℝ) = 2 * H.m := by
    have : H'.m = H.m * Fintype.card Bool := rfl
    rw [this, Fintype.card_bool]; push_cast; ring
  have hΦ : Φ H' ≤ Φ H - δ * U.card / (2 * H.m) := by
    simp only [Φ]
    rw [hm', div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have key : Real.log (H'.Zt t) + δ * H'.Cnt L ≤ 2 * (Real.log (H.Zt t) + δ * H.Cnt L) - δ * U.card := by
      have e1 : (U.card:ℝ) * Real.log (rat t (4*Q) n) ≤ U.card * δ := by gcongr
      have e2 : δ * (H'.Cnt L + 2 * U.card) ≤ δ * (2 * H.Cnt L) := by gcongr
      linarith
    have : (Real.log (H'.Zt t) + δ * H'.Cnt L) * (H.m * (2 * H.m))
        ≤ (2 * (Real.log (H.Zt t) + δ * H.Cnt L) - δ * U.card) * (H.m * (2 * H.m)) := by gcongr
    linarith
  have hU0 : 0 ≤ δ * U.card / (2 * H.m) := by positivity
  have hin : sInf X ≤ Φ H' := csInf_le hXb ⟨H', hP H _ hPH, by linarith, rfl⟩
  have h5 : δ * U.card / (2 * H.m) ≤ η * δ / (2*D) := by linarith
  have h6 : (U.card : ℝ) * D ≤ η * H.m := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h5
    have : δ * (U.card * D) ≤ δ * (η * H.m) := by linarith
    exact le_of_mul_le_mul_left this hδ
  have h7 : ((H.Bad L).card : ℝ) ≤ U.card * ((2*Δ)^n : ℕ) := by exact_mod_cast hUc
  refine h7.trans (le_trans ?_ h6)
  gcongr; simp [D]

end LiftStep

end PartI

section PartJ
open Finset

namespace LiftStep

section Count
variable {N ι : Type} [Fintype N] [DecidableEq N] [DecidableEq ι]

/-- fibre size -/
def fb (x : N → ι) (i : ι) : ℕ := (univ.filter fun a => x a = i).card

/-- product of factorials of the fibre sizes -/
def af (x : N → ι) : ℕ := ∏ i ∈ univ.image x, (fb x i).factorial

lemma af_pos (x : N → ι) : 0 < af x := prod_pos fun _ _ => Nat.factorial_pos _

lemma stab_card (x : N → ι) : (univ.filter fun σ : Equiv.Perm N => x ∘ σ = x).card = af x := by
  rw [← Fintype.card_subtype, DomMulAct.stabilizer_card']
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_subtype]; rfl

lemma coset_card {x X : N → ι} (τ : Equiv.Perm N) (h : x ∘ τ = X) :
    (univ.filter fun σ : Equiv.Perm N => x ∘ σ = X).card = af x := by
  rw [← stab_card]
  refine card_bij' (fun σ _ => σ * τ⁻¹) (fun σ _ => σ * τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    have hσ := (mem_filter.mp hσ).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    funext a
    have h1 := congrFun hσ (τ⁻¹ a)
    have h2 := congrFun h (τ⁻¹ a)
    simp only [Function.comp, Equiv.Perm.mul_apply] at h1 h2 ⊢
    rw [h1, ← h2]; simp
  · intro σ hσ
    have hσ := (mem_filter.mp hσ).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    funext a
    have h1 := congrFun hσ (τ a)
    have h2 := congrFun h a
    simp only [Function.comp, Equiv.Perm.mul_apply] at h1 h2 ⊢
    rw [h1, h2]
  · intro σ _; simp
  · intro σ _; simp

lemma coset_le (x X : N → ι) : (univ.filter fun σ : Equiv.Perm N => x ∘ σ = X).card ≤ af x := by
  rcases (univ.filter fun σ : Equiv.Perm N => x ∘ σ = X).eq_empty_or_nonempty with h | ⟨τ, hτ⟩
  · rw [h]; simp
  · exact (coset_card τ (mem_filter.mp hτ).2).le

lemma exists_match {x y : N → ι} (h : ∀ i, fb x i = fb y i) : ∃ τ : Equiv.Perm N, y ∘ τ = x := by
  have e : ∀ i, Nonempty ({a // x a = i} ≃ {a // y a = i}) := fun i =>
    Fintype.card_eq.mp (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h i)
  exact ⟨Equiv.ofFiberEquiv fun i => (e i).some, funext fun a => Equiv.ofFiberEquiv_map _ a⟩

lemma fb_comp (x : N → ι) (σ : Equiv.Perm N) (i) : fb (x ∘ σ) i = fb x i := by
  unfold fb
  refine card_bij' (fun a _ => σ a) (fun a _ => σ.symm a) ?_ ?_ ?_ ?_ <;> simp

lemma avg_le (x : N → ι) (T : Finset (N → ι)) (hT : ∀ σ : Equiv.Perm N, x ∘ σ ∈ T)
    (g : (N → ι) → ℝ) (hg : ∀ X, 0 ≤ g X) :
    ∑ σ : Equiv.Perm N, g (x ∘ σ) ≤ af x * ∑ X ∈ T, g X := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := T) (g := fun σ : Equiv.Perm N => x ∘ σ)
    (fun σ _ => hT σ), mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2], sum_const, nsmul_eq_mul]
  have : ((univ.filter fun σ : Equiv.Perm N => x ∘ σ = X).card : ℝ) ≤ af x := by
    exact_mod_cast coset_le x X
  exact mul_le_mul_of_nonneg_right this (hg X)

lemma sum_fb (x : N → ι) : ∑ i ∈ univ.image x, fb x i = Fintype.card N := by
  rw [← card_univ, card_eq_sum_card_image x univ]; rfl

lemma prod_fb (x : N → ι) (φ : ι → ℝ) : ∏ a, φ (x a) = ∏ i ∈ univ.image x, φ i ^ fb x i :=
  prod_comp φ x

/-- multinomial probabilities are at most one -/
lemma multi_le [Nonempty N] (x : N → ι) :
    ((Fintype.card N).factorial : ℝ) * ∏ a, ((fb x (x a) : ℝ) / Fintype.card N) ≤ af x := by
  set n := Fintype.card N
  have hn : (0:ℝ) < n := by exact_mod_cast Fintype.card_pos
  rw [prod_fb x fun i => (fb x i : ℝ) / n]
  have h1 := sum_pow_eq_sum_piAntidiag (univ.image x) (fun i => (fb x i : ℝ) / n) n
  have h0 : ∑ i ∈ univ.image x, (fb x i : ℝ) / n = 1 := by
    rw [← sum_div, div_eq_one_iff_eq hn.ne']; exact_mod_cast sum_fb x
  rw [h0, one_pow] at h1
  set k : ι → ℕ := fun i => if i ∈ univ.image x then fb x i else 0
  have hk : k ∈ piAntidiag (univ.image x) n := by
    rw [mem_piAntidiag]
    refine ⟨?_, fun i hi => by by_contra h; exact hi (if_neg h)⟩
    refine Eq.trans ?_ (sum_fb x); exact sum_congr rfl fun i hi => by simp only [k, hi, ↓reduceIte]
  have h2 := single_le_sum (f := fun k : ι → ℕ => (Nat.multinomial (univ.image x) k : ℝ) *
    ∏ i ∈ univ.image x, ((fb x i : ℝ) / n)^k i) (fun k _ => by positivity) hk
  rw [← h1] at h2
  have h3 : ∏ i ∈ univ.image x, ((fb x i : ℝ) / n)^k i = ∏ i ∈ univ.image x, ((fb x i : ℝ) / n)^fb x i :=
    prod_congr rfl fun i hi => by simp only [k, hi, ↓reduceIte]
  have h4 : af x * Nat.multinomial (univ.image x) k = n.factorial := by
    have := Nat.multinomial_spec (univ.image x) k
    have e1 : ∏ i ∈ univ.image x, (k i).factorial = af x :=
      prod_congr rfl fun i hi => by simp only [k, hi, ↓reduceIte]
    have e2 : ∑ i ∈ univ.image x, k i = n := (mem_piAntidiag.mp hk).1
    rw [e1, e2] at this; exact this
  beta_reduce at h2
  rw [h3] at h2
  have h5 : (0:ℝ) < af x := by exact_mod_cast af_pos x
  calc _ = (af x : ℝ) * (Nat.multinomial (univ.image x) k * ∏ i ∈ univ.image x, ((fb x i : ℝ) / n)^fb x i) := by
        rw [← h4]; push_cast; ring
    _ ≤ af x * 1 := by gcongr
    _ = _ := mul_one _

lemma fact_upper (c : ℕ) (hc : 0 < c) : (c.factorial : ℝ) ≤ c * Real.exp 1 * (c / Real.exp 1)^c := by
  induction c, hc using Nat.le_induction with
  | base => simp
  | succ c hc ih =>
    have hc0 : (0:ℝ) < c := by exact_mod_cast hc
    have he := Real.exp_pos 1
    -- (1+1/c)^(c+1) ≥ e
    have key : Real.exp 1 * (c:ℝ)^(c+1) ≤ ((c:ℝ)+1)^(c+1) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < ((c:ℝ)+1)/c by positivity)
      have h2 : 1 ≤ ((c:ℝ)+1) * Real.log (((c:ℝ)+1)/c) := by
        have : 1 - (((c:ℝ)+1)/c)⁻¹ = 1/((c:ℝ)+1) := by field_simp; ring
        rw [this, div_le_iff₀ (by positivity)] at h1; linarith
      have h3 : Real.exp 1 ≤ (((c:ℝ)+1)/c)^(c+1) := by
        rw [← Real.exp_log (show 0 < (((c:ℝ)+1)/c)^(c+1) by positivity), Real.log_pow]
        apply Real.exp_le_exp.mpr; push_cast; exact h2
      rw [div_pow, le_div_iff₀ (by positivity)] at h3; exact h3
    rw [Nat.factorial_succ]; push_cast
    rw [div_pow] at ih ⊢
    calc ((c:ℝ)+1) * c.factorial ≤ (c+1) * (c * Real.exp 1 * (c^c / Real.exp 1^c)) := by gcongr
      _ = (c+1) * (Real.exp 1 * (c:ℝ)^(c+1)) / Real.exp 1^c := by rw [pow_succ]; field_simp
      _ ≤ (c+1) * ((c:ℝ)+1)^(c+1) / Real.exp 1^c := by gcongr
      _ = _ := by rw [pow_succ (Real.exp 1)]; field_simp

/-- the exact type has a polynomially small probability -/
lemma multi_ge [Nonempty N] (x : N → ι) (s : Finset ι) (hs : ∀ a, x a ∈ s) :
    (af x : ℝ) * (1 / (Fintype.card N * Real.exp 1))^s.card ≤
      ((Fintype.card N).factorial : ℝ) * ∏ a, ((fb x (x a) : ℝ) / Fintype.card N) := by
  set n := Fintype.card N
  have hn : (0:ℝ) < n := by exact_mod_cast Fintype.card_pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
  have he := Real.exp_pos 1
  have he1 : (1:ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  rw [prod_fb x fun i => (fb x i : ℝ) / n]
  have hfp : ∀ i ∈ univ.image x, 0 < fb x i := fun i hi => by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    exact card_pos.mpr ⟨a, by simp⟩
  have hfn : ∀ i, fb x i ≤ n := fun i => card_le_univ _
  -- upper bound for the factorials
  have h1 : (af x : ℝ) ≤ ∏ i ∈ univ.image x, ((n * Real.exp 1) * (fb x i / Real.exp 1)^fb x i) := by
    unfold af; push_cast
    refine prod_le_prod (fun _ _ => by positivity) fun i hi => (fact_upper _ (hfp i hi)).trans ?_
    gcongr; exact_mod_cast hfn i
  rw [prod_mul_distrib, prod_const] at h1
  have h2 : ∏ i ∈ univ.image x, ((fb x i : ℝ) / Real.exp 1)^fb x i
      = (n / Real.exp 1)^n * ∏ i ∈ univ.image x, ((fb x i : ℝ) / n)^fb x i := by
    have hsn : ((n:ℝ) / Real.exp 1)^n = ∏ i ∈ univ.image x, ((n:ℝ) / Real.exp 1)^fb x i := by
      rw [prod_pow_eq_pow_sum, sum_fb x]
    rw [hsn, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← mul_pow]; congr 1; field_simp
  have h3 : ((n:ℝ) / Real.exp 1)^n ≤ n.factorial := by
    have := Real.pow_div_factorial_le_exp (n:ℝ) hn.le n
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_pow, div_le_iff₀ (by positivity), ← Real.exp_nat_mul, mul_one, mul_comm]; exact this
  have hcard : (univ.image x).card ≤ s.card := card_le_card fun i hi => by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi; exact hs a
  have hbase : 1 ≤ (n:ℝ) * Real.exp 1 := one_le_mul_of_one_le_of_one_le hn1 he1
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  rw [h2] at h1
  set P := ∏ i ∈ univ.image x, ((fb x i : ℝ) / n)^fb x i
  have hP : 0 ≤ P := by positivity
  calc (af x : ℝ) ≤ _ := h1
    _ ≤ (n * Real.exp 1)^s.card * (n.factorial * P) := by gcongr
    _ = _ := by ring

end Count
end LiftStep

end PartJ

section PartK
open Finset

namespace LiftStep

section Cal
variable {F : Type} [Fintype F] [DecidableEq F]

/-- Calibration: exact rational laws solving the fixed point equations. -/
structure CalD (q : F → ℕ) (R C : (F → ℕ) → ℝ) (π : Equiv.Perm F) (B : ℝ) where
  μ : (F → ℕ) → ℚ
  ν : (F → ℕ) → ℚ
  u : F → ℕ → ℝ
  w : F → ℕ → ℝ
  AR : ℝ
  AC : ℝ
  lam : F → ℝ
  μ0 : ∀ k, 0 ≤ μ k
  ν0 : ∀ k, 0 ≤ ν k
  μ1 : ∑ k ∈ box q, μ k = 1
  ν1 : ∑ k ∈ box q, ν k = 1
  marg : ∀ f i, ∑ k ∈ box q, (if k f = i then μ k else 0) = ∑ l ∈ box q, if l (π f) = i then ν l else 0
  uR : ∀ k ∈ box q, R k * ∏ f, u f (k f) = AR * μ k
  wC : ∀ l ∈ box q, C l * ∏ f, w f (l f) = AC * ν l
  u0 : ∀ f, ∀ i ≤ q f, 0 < u f i
  w0 : ∀ f, ∀ i ≤ q f, 0 < w f i
  link : ∀ f, ∀ i ≤ q f, ((q f).choose i : ℝ) * ((∑ k ∈ box q, if k f = i then μ k else 0 : ℚ) : ℝ)
    = lam f * u f i * w (π f) i
  AR0 : 0 < AR
  AC0 : 0 < AC
  lam0 : ∀ f, 0 < lam f
  B0 : 0 < B
  hB : B ≤ AR * AC * ∏ f, lam f

lemma marg_cover {N : Type} [Fintype N] [DecidableEq N] {q : F → ℕ} {μ : (F → ℕ) → ℚ}
    (h1 : ∑ k ∈ box q, μ k = 1) (x : F × N) (a : ℕ) :
    ∑ K ∈ box (qc N q), (if K x = a then ∏ i, μ (fun f => K (f, i)) else 0)
      = ∑ k ∈ box q, if k x.1 = a then μ k else 0 := by
  have := sum_box_cover (N := N) q (fun i k => if i = x.2 then (if k x.1 = a then μ k else 0) else μ k)
  have hr : ∏ i, ∑ k ∈ box q, (if i = x.2 then (if k x.1 = a then μ k else 0) else μ k)
      = ∑ k ∈ box q, if k x.1 = a then μ k else 0 := by
    rw [← mul_prod_erase univ _ (mem_univ x.2)]
    have : ∏ i ∈ univ.erase x.2, ∑ k ∈ box q, (if i = x.2 then (if k x.1 = a then μ k else 0) else μ k) = 1 :=
      prod_eq_one fun i hi => by
        simp only [if_neg (ne_of_mem_erase hi)]; exact h1
    rw [this, mul_one]
    simp only [↓reduceIte]
  rw [← hr, ← this]
  refine sum_congr rfl fun K _ => ?_
  by_cases hK : K x = a
  · rw [if_pos hK]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i = x.2
    · subst hi
      have : K (x.1, x.2) = a := hK
      simp only [this, ↓reduceIte]
    · rw [if_neg hi]
  · rw [if_neg hK]
    symm
    refine prod_eq_zero (mem_univ x.2) ?_
    have : ¬ K (x.1, x.2) = a := hK
    simp only [this, ↓reduceIte]

/-- calibrations lift to covers -/
def CalD.cover {q : F → ℕ} {R C : (F → ℕ) → ℝ} {π : Equiv.Perm F} {B : ℝ} (h : CalD q R C π B)
    (N : Type) [Fintype N] [DecidableEq N] (τ : F → Equiv.Perm N) :
    CalD (qc N q) (Rc N R) (Rc N C) (cv π τ) (B ^ Fintype.card N) where
  μ := fun K => ∏ i, h.μ fun f => K (f, i)
  ν := fun K => ∏ i, h.ν fun f => K (f, i)
  u := fun x => h.u x.1
  w := fun x => h.w x.1
  AR := h.AR ^ Fintype.card N
  AC := h.AC ^ Fintype.card N
  lam := fun x => h.lam x.1
  μ0 := fun _ => prod_nonneg fun _ _ => h.μ0 _
  ν0 := fun _ => prod_nonneg fun _ _ => h.ν0 _
  μ1 := by rw [sum_box_cover q fun _ k => h.μ k]; simp [h.μ1]
  ν1 := by rw [sum_box_cover q fun _ k => h.ν k]; simp [h.ν1]
  marg := fun x a => by
    rw [marg_cover h.μ1, marg_cover h.ν1]; exact h.marg x.1 a
  uR := fun K hK => by
    rw [mem_box] at hK
    unfold Rc
    rw [Fintype.prod_prod_type_right, ← prod_mul_distrib]
    rw [prod_congr rfl fun i _ => h.uR (fun f => K (f, i)) (mem_box.mpr fun f => hK (f, i))]
    rw [prod_mul_distrib, prod_const, card_univ]; push_cast; rfl
  wC := fun K hK => by
    rw [mem_box] at hK
    unfold Rc
    rw [Fintype.prod_prod_type_right, ← prod_mul_distrib]
    rw [prod_congr rfl fun i _ => h.wC (fun f => K (f, i)) (mem_box.mpr fun f => hK (f, i))]
    rw [prod_mul_distrib, prod_const, card_univ]; push_cast; rfl
  u0 := fun x => h.u0 x.1
  w0 := fun x => h.w0 x.1
  link := fun x a ha => by rw [marg_cover h.μ1]; exact h.link x.1 a ha
  AR0 := pow_pos h.AR0 _
  AC0 := pow_pos h.AC0 _
  lam0 := fun x => h.lam0 x.1
  B0 := pow_pos h.B0 _
  hB := by
    rw [Fintype.prod_prod_type_right]
    simp only [prod_const, card_univ]
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ h.B0.le h.hB _

lemma exists_type {ι : Type} [DecidableEq ι] (s : Finset ι) (c : ι → ℕ) {n : ℕ} (h : ∑ i ∈ s, c i = n) :
    ∃ x : Fin n → ι, (∀ a, x a ∈ s) ∧ ∀ i ∈ s, fb x i = c i := by
  have hc : Fintype.card (Σ i : s, Fin (c i)) = Fintype.card (Fin n) := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    rw [← h]; exact sum_coe_sort s c
  obtain ⟨e⟩ := Fintype.card_eq.mp hc
  refine ⟨fun a => (e.symm a).1.1, fun a => (e.symm a).1.2, fun i hi => ?_⟩
  unfold fb
  rw [← Fintype.card_subtype, ← Fintype.card_fin (c i)]
  refine Fintype.card_congr ?_
  refine (e.symm.subtypeEquiv (p := fun a => (e.symm a).1.1 = i) (q := fun s => s.1.1 = i)
    fun a => Iff.rfl).trans ?_
  refine ⟨fun s => ⟨s.1.2.1, by have := s.1.2.2; have h := s.2; simpa only [h] using this⟩,
    fun j => ⟨⟨⟨i, hi⟩, j⟩, rfl⟩, ?_, ?_⟩
  · rintro ⟨⟨⟨i', hi'⟩, j⟩, h⟩; obtain rfl : i' = i := h; rfl
  · intro j; rfl

lemma sum_box_sheets {N : Type} [Fintype N] [DecidableEq N] {M : Type*} [AddCommMonoid M]
    (q : F → ℕ) (G : (N → F → ℕ) → M) :
    ∑ K ∈ box (qc N q), G (fun i f => K (f, i)) = ∑ X ∈ Fintype.piFinset fun _ : N => box q, G X := by
  refine sum_nbij' (fun K i f => K (f, i)) (fun G x => G x.2 x.1) ?_ ?_ ?_ ?_ ?_
  · intro K hK; rw [mem_box] at hK; rw [Fintype.mem_piFinset]; intro i; rw [mem_box]
    intro f; exact hK (f, i)
  · intro G hG; rw [Fintype.mem_piFinset] at hG; rw [mem_box]; intro x
    exact mem_box.mp (hG x.2) x.1
  · intro K _; rfl
  · intro G _; rfl
  · intro K _; rfl

variable {N : Type} [Fintype N] [DecidableEq N]

/-- the hard weight of a pair of sheet configurations -/
def TT (q : F → ℕ) (R C : (F → ℕ) → ℝ) (π : Equiv.Perm F) (τ : F → Equiv.Perm N) (X Y : N → F → ℕ) : ℝ :=
  (∏ i, R (X i)) * (∏ i, C (Y i)) *
    ∏ f, ∏ i, if X i f = Y (τ f i) (π f) then ((q f).choose (X i f) : ℝ) else 0

lemma Z_hard (q : F → ℕ) (R C : (F → ℕ) → ℝ) (π : Equiv.Perm F) (τ : F → Equiv.Perm N) :
    Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun _ => (1:ℝ)) =
      ∑ X ∈ Fintype.piFinset fun _ : N => box q, ∑ Y ∈ Fintype.piFinset fun _ : N => box q,
        TT q R C π τ X Y := by
  unfold Z
  rw [← sum_box_sheets q (fun X => ∑ Y ∈ Fintype.piFinset fun _ : N => box q, TT q R C π τ X Y)]
  refine sum_congr rfl fun K _ => ?_
  rw [← sum_box_sheets q (fun Y => TT q R C π τ (fun i f => K (f, i)) Y)]
  refine sum_congr rfl fun L _ => ?_
  simp only [half_a, half_b]
  norm_num
  rw [Fintype.prod_prod_type]
  simp only [ker_one]
  rfl

lemma TT_nonneg {q : F → ℕ} {R C : (F → ℕ) → ℝ} (hR : ∀ k, 0 ≤ R k) (hC : ∀ k, 0 ≤ C k)
    (π : Equiv.Perm F) (τ : F → Equiv.Perm N) (X Y) : 0 ≤ TT q R C π τ X Y :=
  mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => hR _) (prod_nonneg fun _ _ => hC _))
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split_ifs <;> positivity)

/-- summing over all matchings -/
lemma sum_TT (q : F → ℕ) (R C : (F → ℕ) → ℝ) (π : Equiv.Perm F) (X Y : N → F → ℕ)
    (h : ∀ f i, fb (fun a => X a f) i = fb (fun a => Y a (π f)) i) (σ σ' : Equiv.Perm N) :
    ∑ τ : F → Equiv.Perm N, TT q R C π τ (X ∘ σ) (Y ∘ σ') =
      (∏ i, R (X i)) * (∏ i, C (Y i)) * (∏ f, ∏ i, ((q f).choose (X i f) : ℝ)) *
        ∏ f, (af (fun a => Y a (π f)) : ℝ) := by
  have e : ∀ τ : F → Equiv.Perm N, TT q R C π τ (X ∘ σ) (Y ∘ σ') =
      (∏ i, R (X i)) * (∏ i, C (Y i)) * (∏ f, ∏ i, ((q f).choose (X i f) : ℝ)) *
        ∏ f, if (fun a => Y a (π f)) ∘ (σ' * τ f) = (fun a => X a f) ∘ σ then (1:ℝ) else 0 := by
    intro τ
    unfold TT
    rw [mul_assoc ((∏ i, R (X i)) * ∏ i, C (Y i)), ← prod_mul_distrib (s := (univ : Finset F))]
    congr 1
    · congr 1
      · exact Equiv.prod_comp σ fun i => R (X i)
      · exact Equiv.prod_comp σ' fun i => C (Y i)
    · refine prod_congr rfl fun f _ => ?_
      split_ifs with hh
      · rw [mul_one]
        refine Eq.trans ?_ (Equiv.prod_comp σ fun i => ((q f).choose (X i f) : ℝ))
        refine prod_congr rfl fun i _ => ?_
        have := congrFun hh i
        simp only [Function.comp, Equiv.Perm.mul_apply] at this ⊢
        rw [if_pos this.symm]
      · rw [mul_zero]
        obtain ⟨i, hi⟩ : ∃ i, ((fun a => Y a (π f)) ∘ (σ' * τ f)) i ≠ ((fun a => X a f) ∘ σ) i := by
          by_contra hcon; push Not at hcon; exact hh (funext hcon)
        refine prod_eq_zero (mem_univ i) (if_neg fun h => hi ?_)
        simpa using h.symm
  rw [sum_congr rfl fun τ _ => e τ, ← mul_sum]
  congr 1
  have := prod_univ_sum (fun _ : F => (univ : Finset (Equiv.Perm N)))
    (fun f ρ => if (fun a => Y a (π f)) ∘ (σ' * ρ) = (fun a => X a f) ∘ σ then (1:ℝ) else 0)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  refine prod_congr rfl fun f _ => ?_
  rw [sum_boole]
  norm_cast
  obtain ⟨ρ, hρ⟩ := exists_match (x := (fun a => X a f) ∘ σ) (y := fun a => Y a (π f))
    fun i => by rw [fb_comp]; exact h f i
  rw [← coset_card ρ hρ]
  refine card_bij' (fun ρ _ => σ' * ρ) (fun ρ _ => σ'⁻¹ * ρ) ?_ ?_ ?_ ?_
  · intro ρ h
    have h := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _, h⟩
  · intro ρ h
    have h := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [mul_inv_cancel_left]; exact h
  · intro ρ _; simp
  · intro ρ _; simp

lemma alg_total {aX aY M b l ε nf PX PY w P Af S : ℝ} (hM : 0 < M) (hb : 0 ≤ b) (hbl : b ≤ l)
    (hε : 0 < ε) (hX : 0 < aX) (hY : 0 < aY) (hw : 0 ≤ w)
    (c1 : aX * ε ≤ nf * PX) (c2 : aY * ε ≤ nf * PY) (d1 : w * P = l * (PX * PY)) (d2 : M * P ≤ Af)
    (low : nf^2 * (w * Af) ≤ aX * (aY * S)) : M * (b * (ε*ε)) ≤ S := by
  have h1 : 0 < aX * ε := mul_pos hX hε
  have h2 : 0 < aY * ε := mul_pos hY hε
  have hl : 0 ≤ l := hb.trans hbl
  have total : aX * (aY * (M * (b * (ε*ε)))) ≤ aX * (aY * S) := by
    refine le_trans ?_ low
    calc aX * (aY * (M * (b * (ε*ε)))) = (M * b) * ((aX * ε) * (aY * ε)) := by ring
      _ ≤ (M * l) * ((nf * PX) * (nf * PY)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbl hM.le)
            (mul_le_mul c1 c2 h2.le (h1.le.trans c1)) (mul_pos h1 h2).le (mul_nonneg hM.le hl)
      _ = nf^2 * (M * (l * (PX * PY))) := by ring
      _ = nf^2 * (w * (M * P)) := by rw [← d1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d2 hw) (sq_nonneg _)
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left total hX) hY

set_option maxHeartbeats 1000000 in
/-- **Some cover is good.** -/
theorem exists_good {q : F → ℕ} {R C : (F → ℕ) → ℝ} {π : Equiv.Perm F} {B : ℝ} (h : CalD q R C π B)
    (hπ : ∀ f, q (π f) = q f) (hR : ∀ k, 0 ≤ R k) (hC : ∀ k, 0 ≤ C k) (n0 : ℕ) :
    ∃ n > n0, ∃ τ : F → Equiv.Perm (Fin n),
      B^n * (1/(n * Real.exp 1))^(2 * (box q).card) ≤
        Z (qc (Fin n) q) (Rc (Fin n) R) (Rc (Fin n) C) (cv π τ) (fun _ => (1:ℝ)) := by
  classical
  -- common denominator
  set d : ℕ := (∏ k ∈ box q, (h.μ k).den) * ∏ k ∈ box q, (h.ν k).den
  have hd : 0 < d := Nat.mul_pos (prod_pos fun _ _ => Rat.den_pos _) (prod_pos fun _ _ => Rat.den_pos _)
  set n := d * (n0+1)
  have hnn : n0 < n := by have : 1 * (n0+1) ≤ d * (n0+1) := Nat.mul_le_mul_right _ hd
                          omega
  have hn : 0 < n := by omega
  have int : ∀ x : ℚ, 0 ≤ x → x.den ∣ n → ∃ c : ℕ, (c : ℚ) = n * x := by
    intro x hx ⟨e, he⟩
    refine ⟨e * x.num.toNat, ?_⟩
    have h1 : ((x.num.toNat : ℕ) : ℚ) = x.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
    have h2 : x * x.den = x.num := Rat.mul_den_eq_num x
    push_cast; rw [h1, ← h2, he]; push_cast; ring
  have dμ : ∀ k ∈ box q, (h.μ k).den ∣ n := fun k hk =>
    ((dvd_prod_of_mem (fun k => (h.μ k).den) hk).mul_right _).mul_right _
  have dν : ∀ k ∈ box q, (h.ν k).den ∣ n := fun k hk =>
    ((dvd_prod_of_mem (fun k => (h.ν k).den) hk).mul_left _).mul_right _
  have key : ∀ μ : (F → ℕ) → ℚ, (∀ k, 0 ≤ μ k) → ∑ k ∈ box q, μ k = 1 → (∀ k ∈ box q, (μ k).den ∣ n) →
      ∃ X : Fin n → F → ℕ, (∀ a, X a ∈ box q) ∧ ∀ k ∈ box q, (fb X k : ℚ) = n * μ k := by
    intro μ m0 m1 md
    choose! c hc using fun k hk => int (μ k) (m0 k) (md k hk)
    obtain ⟨X, h1, h2⟩ := exists_type (box q) c (n := n) (by
      have : ((∑ k ∈ box q, c k : ℕ) : ℚ) = n := by
        push_cast; rw [sum_congr rfl hc, ← mul_sum, m1, mul_one]
      exact_mod_cast this)
    exact ⟨X, h1, fun k hk => by rw [h2 k hk]; exact hc k hk⟩
  obtain ⟨X, hXb, hX⟩ := key h.μ h.μ0 h.μ1 dμ
  obtain ⟨Y, hYb, hY⟩ := key h.ν h.ν0 h.ν1 dν
  have hnQ : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  -- marginals
  have mg : ∀ (μ : (F → ℕ) → ℚ) (X : Fin n → F → ℕ), (∀ a, X a ∈ box q) →
      (∀ k ∈ box q, (fb X k : ℚ) = n * μ k) → ∀ f i,
      (fb (fun a => X a f) i : ℚ) = n * ∑ k ∈ box q, if k f = i then μ k else 0 := by
    intro μ X h1 h2 f i
    have : fb (fun a => X a f) i = ∑ k ∈ box q, if k f = i then fb X k else 0 := by
      unfold fb
      rw [card_eq_sum_card_fiberwise (f := X) (t := box q) (fun a _ => h1 a)]
      refine sum_congr rfl fun k _ => ?_
      rw [filter_filter]
      split_ifs with hk
      · congr 1; ext a; simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by rw [h]; exact hk, h⟩
      · rw [card_eq_zero, filter_eq_empty_iff]
        rintro a _ ⟨h3, h4⟩; exact hk (by rw [← h4]; exact h3)
    rw [this]; push_cast; rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    split_ifs
    · exact h2 k hk
    · simp
  have hmatch : ∀ f i, fb (fun a => X a f) i = fb (fun a => Y a (π f)) i := by
    intro f i
    have a1 := mg h.μ X hXb hX f i
    have a2 := mg h.ν Y hYb hY (π f) i
    rw [h.marg f i] at a1
    exact_mod_cast a1.trans a2.symm
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set S := ∑ τ : F → Equiv.Perm (Fin n), Z (qc (Fin n) q) (Rc (Fin n) R) (Rc (Fin n) C) (cv π τ) (fun _ => (1:ℝ))
  set WX := ∏ i, R (X i)
  set WY := ∏ i, C (Y i)
  set E := ∏ f, ∏ i, ((q f).choose (X i f) : ℝ)
  set Af := ∏ f, (af (fun a => Y a (π f)) : ℝ)
  have nf : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have low : (n.factorial : ℝ)^2 * (WX * WY * E * Af) ≤ af X * (af Y * S) := by
    have e1 : ∑ σ : Equiv.Perm (Fin n), ∑ σ' : Equiv.Perm (Fin n), ∑ τ : F → Equiv.Perm (Fin n),
        TT q R C π τ (X ∘ σ) (Y ∘ σ') = (n.factorial : ℝ)^2 * (WX * WY * E * Af) := by
      rw [sum_congr rfl fun σ _ => sum_congr rfl fun σ' _ => sum_TT q R C π X Y hmatch σ σ']
      rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, nf]; ring
    rw [← e1]
    have hX' : ∀ σ : Equiv.Perm (Fin n), X ∘ σ ∈ Fintype.piFinset fun _ : Fin n => box q := fun σ =>
      Fintype.mem_piFinset.mpr fun a => hXb _
    have hY' : ∀ σ : Equiv.Perm (Fin n), Y ∘ σ ∈ Fintype.piFinset fun _ : Fin n => box q := fun σ =>
      Fintype.mem_piFinset.mpr fun a => hYb _
    have tn := fun τ X Y => TT_nonneg (q := q) hR hC π (N := Fin n) τ X Y
    calc _ ≤ ∑ σ : Equiv.Perm (Fin n), (af Y : ℝ) * ∑ Y' ∈ Fintype.piFinset fun _ : Fin n => box q,
          ∑ τ : F → Equiv.Perm (Fin n), TT q R C π τ (X ∘ σ) Y' := sum_le_sum fun σ _ =>
            avg_le Y _ hY' (fun Y' => ∑ τ : F → Equiv.Perm (Fin n), TT q R C π τ (X ∘ σ) Y')
              fun Y' => sum_nonneg fun τ _ => tn _ _ _
      _ ≤ af X * ∑ X' ∈ Fintype.piFinset fun _ : Fin n => box q, ((af Y : ℝ) *
          ∑ Y' ∈ Fintype.piFinset fun _ : Fin n => box q,
          ∑ τ : F → Equiv.Perm (Fin n), TT q R C π τ X' Y') :=
            avg_le X _ hX' (fun X' => (af Y : ℝ) * ∑ Y' ∈ Fintype.piFinset fun _ : Fin n => box q,
              ∑ τ : F → Equiv.Perm (Fin n), TT q R C π τ X' Y')
              fun X' => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun τ _ => tn _ _ _)
      _ = _ := by
          rw [← mul_sum]
          have : S = ∑ X' ∈ Fintype.piFinset fun _ : Fin n => box q,
              ∑ Y' ∈ Fintype.piFinset fun _ : Fin n => box q,
              ∑ τ : F → Equiv.Perm (Fin n), TT q R C π τ X' Y' := by
            simp only [S, Z_hard]
            rw [sum_comm]
            refine sum_congr rfl fun X' _ => ?_
            rw [sum_comm]
          rw [this]
  -- the algebra
  have hXq : ∀ a f, X a f ≤ q f := fun a f => mem_box.mp (hXb a) f
  have hYq : ∀ a f, Y a f ≤ q f := fun a f => mem_box.mp (hYb a) f
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set PX : ℝ := ∏ a, ((fb X (X a) : ℝ) / n)
  set PY : ℝ := ∏ a, ((fb Y (Y a) : ℝ) / n)
  set Pf : F → ℝ := fun f => ∏ a, ((fb (fun a => Y a (π f)) (Y a (π f)) : ℝ) / n)
  set UU := ∏ a, ∏ f, h.u f (X a f)
  set WW := ∏ a, ∏ f, h.w f (Y a f)
  have hUU : 0 < UU := prod_pos fun a _ => prod_pos fun f _ => h.u0 f _ (hXq a f)
  have hWW : 0 < WW := prod_pos fun a _ => prod_pos fun f _ => h.w0 f _ (hYq a f)
  have fr : ∀ (μ : (F → ℕ) → ℚ) (X : Fin n → F → ℕ), (∀ a, X a ∈ box q) →
      (∀ k ∈ box q, (fb X k : ℚ) = n * μ k) → ∀ a, ((fb X (X a) : ℝ) / n) = μ (X a) := by
    intro μ X h1 h2 a
    have := h2 _ (h1 a)
    have h3 : (fb X (X a) : ℝ) = n * μ (X a) := by exact_mod_cast this
    rw [h3]; field_simp
  have a1 : WX * UU = h.AR^n * PX := by
    simp only [WX, UU, PX]
    rw [← prod_mul_distrib, prod_congr rfl fun a _ => h.uR (X a) (hXb a), prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin]
    congr 1
    exact prod_congr rfl fun a _ => (fr h.μ X hXb hX a).symm
  have a2 : WY * WW = h.AC^n * PY := by
    simp only [WY, WW, PY]
    rw [← prod_mul_distrib, prod_congr rfl fun a _ => h.wC (Y a) (hYb a), prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin]
    congr 1
    exact prod_congr rfl fun a _ => (fr h.ν Y hYb hY a).symm
  -- moving column products to rows
  have mv : ∀ f (g : ℕ → ℝ), ∏ a, g (X a f) = ∏ a, g (Y a (π f)) := by
    intro f g
    obtain ⟨ρ, hρ⟩ := exists_match (hmatch f)
    refine Eq.trans ?_ (Equiv.prod_comp ρ fun a => g (Y a (π f)))
    exact prod_congr rfl fun a _ => by rw [← congrFun hρ a]; rfl
  have a3 : E * ∏ f, Pf f = (∏ f, h.lam f)^n * (UU * WW) := by
    have e1 : ∀ f, (∏ a, ((q f).choose (X a f) : ℝ)) * Pf f
        = h.lam f ^ n * ((∏ a, h.u f (X a f)) * ∏ a, h.w (π f) (Y a (π f))) := by
      intro f
      have : Pf f = ∏ a, ((fb (fun a => X a f) (X a f) : ℝ) / n) := by
        rw [mv f fun i => (fb (fun a => X a f) i : ℝ) / n]
        exact prod_congr rfl fun a _ => by rw [hmatch f]
      rw [this, ← mv f (h.w (π f)), ← prod_mul_distrib, ← prod_mul_distrib]
      have hc : h.lam f ^ n = ∏ _a : Fin n, h.lam f := by simp
      rw [hc, ← prod_mul_distrib]
      refine prod_congr rfl fun a _ => ?_
      have l1 := h.link f (X a f) (hXq a f)
      have l2 := mg h.μ X hXb hX f (X a f)
      have l3 : (fb (fun a => X a f) (X a f) : ℝ) = n *
          ((∑ k ∈ box q, if k f = X a f then h.μ k else 0 : ℚ) : ℝ) := by exact_mod_cast l2
      rw [l3, mul_div_cancel_left₀ _ hnR, l1]; ring
    simp only [E]
    rw [← prod_mul_distrib, prod_congr rfl fun f _ => e1 f, prod_mul_distrib, prod_mul_distrib, prod_pow]
    congr 2
    · exact prod_comm
    · rw [Equiv.prod_comp π fun f => ∏ a, h.w f (Y a f)]; exact prod_comm
  have b1 : ∀ f, (n.factorial : ℝ) * Pf f ≤ af (fun a => Y a (π f)) := fun f => by
    have := multi_le fun a => Y a (π f)
    rwa [Fintype.card_fin] at this
  have Pfpos : ∀ f, 0 < Pf f := fun f => prod_pos fun a _ => by
    refine div_pos ?_ hn0
    exact_mod_cast card_pos.mpr ⟨a, by simp⟩
  have PXpos : 0 < PX := prod_pos fun a _ => by
    refine div_pos ?_ hn0
    exact_mod_cast card_pos.mpr ⟨a, by simp⟩
  have PYpos : 0 < PY := prod_pos fun a _ => by
    refine div_pos ?_ hn0
    exact_mod_cast card_pos.mpr ⟨a, by simp⟩
  set ε : ℝ := (1/(n * Real.exp 1))^(box q).card
  have hε : 0 < ε := by positivity
  have c1 : (af X : ℝ) * ε ≤ n.factorial * PX := by
    have := multi_ge X (box q) hXb
    rwa [Fintype.card_fin] at this
  have c2 : (af Y : ℝ) * ε ≤ n.factorial * PY := by
    have := multi_ge Y (box q) hYb
    rwa [Fintype.card_fin] at this
  have hfac : (0:ℝ) < n.factorial := by positivity
  have hafX : (0:ℝ) < af X := by exact_mod_cast af_pos X
  have hafY : (0:ℝ) < af Y := by exact_mod_cast af_pos Y
  have WXn : 0 ≤ WX := prod_nonneg fun _ _ => hR _
  have WYn : 0 ≤ WY := prod_nonneg fun _ _ => hC _
  have En : 0 ≤ E := prod_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity
  set Λ := h.AR * h.AC * ∏ f, h.lam f
  have d1 : WX * WY * E * ∏ f, Pf f = Λ^n * (PX * PY) := by
    have : (WX * WY * E * ∏ f, Pf f) * (UU * WW) = (Λ^n * (PX * PY)) * (UU * WW) := by
      calc _ = (WX * UU) * (WY * WW) * (E * ∏ f, Pf f) := by ring
        _ = _ := by rw [a1, a2, a3]; simp only [Λ, mul_pow]; ring
    exact mul_right_cancel₀ (mul_pos hUU hWW).ne' this
  have d2 : (n.factorial : ℝ)^(Fintype.card F) * ∏ f, Pf f ≤ Af := by
    have : (n.factorial : ℝ)^(Fintype.card F) = ∏ _f : F, (n.factorial : ℝ) := by simp
    rw [this, ← prod_mul_distrib]
    exact prod_le_prod (fun f _ => (mul_pos hfac (Pfpos f)).le) fun f _ => b1 f
  set M := (n.factorial : ℝ)^(Fintype.card F)
  have hM : 0 < M := by positivity
  have hS : M * (B^n * (ε*ε)) ≤ S :=
    alg_total hM (pow_pos h.B0 n).le (pow_le_pow_left₀ h.B0.le h.hB n) hε hafX hafY
      (mul_nonneg (mul_nonneg WXn WYn) En) c1 c2 d1 d2 low
  have hMc : M = ∑ _τ : F → Equiv.Perm (Fin n), (1:ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, Nat.cast_pow, nf]
  rw [hMc, sum_mul] at hS
  obtain ⟨τ, _, hτ⟩ := exists_le_of_sum_le univ_nonempty hS
  refine ⟨n, hnn, τ, ?_⟩
  rw [one_mul] at hτ
  rw [two_mul, pow_add]; exact hτ

end Cal
end LiftStep

end PartK

section PartL
open Finset

namespace LiftStep

lemma ker_hard {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q k l : ℕ) :
    a^q * ker (1:ℝ) 0 q k l ≤ ker a b q k l := by
  rw [ker_one]
  split_ifs with h
  · subst h; exact ker_diag ha hb q k
  · rw [mul_zero]; exact ker_nonneg ha hb _ _ _

lemma Z_hard_le {F : Type} [Fintype F] [DecidableEq F] {q : F → ℕ} {R C : (F → ℕ) → ℝ}
    (hR : ∀ k, 0 ≤ R k) (hC : ∀ k, 0 ≤ C k) (π : Equiv.Perm F) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((1+t)/2)^(∑ f, q f) * Z q R C π (fun _ => (1:ℝ)) ≤ Z q R C π (fun _ => t) := by
  unfold Z
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  simp only [half_a, half_b]
  have e1 : ((1:ℝ)+1)/2 = 1 := by norm_num
  have e2 : ((1:ℝ)-1)/2 = 0 := by norm_num
  rw [e1, e2, ← prod_pow_eq_pow_sum, mul_left_comm, ← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hR _) (hC _))
  refine prod_le_prod (fun f _ => mul_nonneg (by positivity) (ker_nonneg zero_le_one le_rfl _ _ _))
    fun f _ => ker_hard (by linarith) (by linarith) _ _ _

lemma ker_cont (q k l : ℕ) : Continuous fun x : ℝ × ℝ => ker x.1 x.2 q k l := by
  induction q generalizing k l with
  | zero => simp only [ker]; exact continuous_const
  | succ q ih =>
    simp only [ker]
    refine (continuous_fst.mul ((ih k l).add ?_)).add (continuous_snd.mul (Continuous.add ?_ ?_))
    all_goals split_ifs
    all_goals first | exact ih _ _ | exact continuous_const

lemma Z_cont {F : Type} [Fintype F] [DecidableEq F] (q : F → ℕ) (R C : (F → ℕ) → ℝ) (π : Equiv.Perm F) :
    Continuous fun t : ℝ => Z q R C π (fun _ => t) := by
  unfold Z
  refine continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun l _ => ?_
  refine continuous_const.mul (continuous_finset_prod _ fun f _ => ?_)
  exact (ker_cont (q f) (k f) (l (π f))).comp (f := fun t : ℝ =>
    ((1 + t) * algebraMap ℝ ℝ (1/2), (1 - t) * algebraMap ℝ ℝ (1/2))) (by fun_prop)

variable {a Q Δ : ℕ} {κ : ℝ}

set_option maxHeartbeats 1000000 in
/-- the soft bound -/
theorem soft_bound (hκ : 0 < κ) {β : ℝ} (hβ : 0 < β) (G : Sys a Q Δ κ)
    (hG : Nonempty (CalD G.q G.R G.C G.π (β^G.m))) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    G.m * (Real.log β + Q * a * Real.log ((1+t)/2)) ≤ Real.log (G.Zt t) := by
  have hGm : (0:ℝ) < G.m := by exact_mod_cast G.hm
  have h1t : 0 < 1 - t := by linarith
  suffices H : ∀ e : ℝ, 0 < e →
      Real.log β + Q * a * Real.log ((1+t)/2) - (a+3) * e ≤ Real.log (G.Zt t) / G.m by
    have : Real.log β + Q * a * Real.log ((1+t)/2) ≤ Real.log (G.Zt t) / G.m := by
      refine le_of_forall_pos_le_add fun e he => ?_
      have := H (e/(a+3)) (by positivity)
      have e1 : ((a:ℝ)+3) * (e/(a+3)) = e := by field_simp
      rw [e1] at this; linarith
    rw [le_div_iff₀ hGm] at this; linarith
  intro e he
  obtain ⟨L, hL⟩ := rat_lim h0 h1 (2*Q) he
  have hrat : Real.log (rat t (2*Q) L) ≤ e := by
    have := hL L le_rfl
    have h2 := rat_ge h0 h1 (2*Q) L
    have h3 := Real.log_le_sub_one_of_pos (show 0 < rat t (2*Q) L by linarith)
    linarith
  have hratp : 0 < rat t (2*Q) L := by have := rat_ge h0 h1 (2*Q) L; linarith
  set ℓ := Real.log (2/(1-t))
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ h1t]; linarith)
  set δ := e / (G.Cnt L + 1)
  set η := e / (Q * ℓ + 1)
  have hδ : 0 < δ := by positivity
  have hη : 0 < η := by positivity
  obtain ⟨H, ⟨hcal⟩, hH1, hH2⟩ := exists_thin hκ (fun S => Nonempty (CalD S.q S.R S.C S.π (β^S.m)))
    (fun S τ ⟨h⟩ => ⟨by
      have := h.cover Bool τ
      rw [← pow_mul] at this; exact this⟩) G hG h0 h1 L hδ hη
  have hHm : (0:ℝ) < H.m := by exact_mod_cast H.hm
  -- choose the number of sheets
  set b := (box H.q).card
  have hlim : Filter.Tendsto (fun n : ℕ => (2*b:ℝ) * (Real.log n / n) + (2*b:ℝ) * (1/(n:ℝ))) Filter.atTop (nhds 0) := by
    have l1 : Filter.Tendsto (fun n : ℕ => Real.log n / n) Filter.atTop (nhds 0) := by
      have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      exact this
    have l2 : Filter.Tendsto (fun n : ℕ => 1/(n:ℝ)) Filter.atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
    simpa using (l1.const_mul (2*b:ℝ)).add (l2.const_mul (2*b:ℝ))
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds he))
  obtain ⟨n, hn, τ, hτ⟩ := exists_good hcal H.hπ H.sR.nn H.sC.nn n0
  have hnp : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hnp
  haveI : Nonempty (Fin n) := ⟨⟨0, hnp⟩⟩
  have hnn := hn0 n hn.le
  set z := Z (qc (Fin n) H.q) (Rc (Fin n) H.R) (Rc (Fin n) H.C) (cv H.π τ) (fun _ => t)
  have lower := Z_hard_le H.sR.cover.nn H.sC.cover.nn (q := qc (Fin n) H.q) (cv H.π τ) h0.le h1.le
  have upper := thin_final H.lR H.lC H.hπ H.nR H.nC H.sR H.sC H.hQ h0 h1
    (triv_of_bad H.r H.c H.π (Fin n) L) τ
  have hα : 0 < (1+t)/2 := by linarith
  have hα1 : (1+t)/2 ≤ 1 := by linarith
  have hsum : ∑ x, qc (Fin n) H.q x ≤ Q * (a * H.m) * n := by
    refine (sum_le_card_nsmul _ _ Q fun x _ => H.hQ x.1).trans ?_
    rw [smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin]
    calc _ = Q * Fintype.card H.F * n := by ring
      _ ≤ _ := by gcongr; exact H.hF
  have e1 : (0:ℝ) < (β^H.m)^n * (1/(n * Real.exp 1))^(2*b) := by positivity
  have low2 : ((1+t)/2)^(Q * (a * H.m) * n) * ((β^H.m)^n * (1/(n * Real.exp 1))^(2*b)) ≤ z := by
    refine le_trans ?_ lower
    gcongr ?_ * ?_
    exact pow_le_pow_of_le_one hα.le hα1 hsum
  have hZ := H.Zt_pos h0.le h1
  have up2 : z ≤ (2/(1-t))^(Q * (H.Bad L).card * n) * (rat t (2*Q) L)^(Fintype.card H.F * n) * (H.Zt t)^n := by
    have := upper; rw [Fintype.card_fin] at this; exact this
  have hlog := Real.log_le_log (by positivity) (low2.trans up2)
  have h2t : 0 < 2/(1-t) := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at hlog
  simp only [Real.log_pow] at hlog
  rw [one_div, Real.log_inv, Real.log_mul hnR.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
  push_cast at hlog
  -- estimates
  have f1 : (Fintype.card H.F : ℝ) * n * Real.log (rat t (2*Q) L) ≤ a * H.m * n * e := by
    have : (Fintype.card H.F : ℝ) ≤ a * H.m := by exact_mod_cast H.hF
    have hr0 : 0 ≤ Real.log (rat t (2*Q) L) := Real.log_nonneg (rat_ge h0 h1 _ _)
    gcongr
  have f2 : (Q:ℝ) * (H.Bad L).card * n * ℓ ≤ e * H.m * n := by
    have h3 : (Q:ℝ) * ℓ * η ≤ e := by
      simp only [η]; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) Q) hℓ]
    calc _ ≤ (Q:ℝ) * (η * H.m) * n * ℓ := by gcongr
      _ = (Q * ℓ * η) * H.m * n := by ring
      _ ≤ _ := by gcongr
  have f3 : 2 * (b:ℝ) * (Real.log n + 1) ≤ e * n := by
    have : ((2*b:ℝ) * (Real.log n / n) + (2*b:ℝ) * (1/(n:ℝ))) * n ≤ e * n := by gcongr
    have e2 : ((2*b:ℝ) * (Real.log n / n) + (2*b:ℝ) * (1/(n:ℝ))) * n = 2 * (b:ℝ) * (Real.log n + 1) := by
      field_simp
    linarith
  have hHm1 : (1:ℝ) ≤ H.m := by exact_mod_cast H.hm
  have f3' : e * n ≤ e * H.m * n := by nlinarith [mul_pos he hnR]
  have f4 : δ * G.Cnt L / G.m ≤ e := by
    have g1 : δ * G.Cnt L ≤ e := by
      simp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have g2 : (1:ℝ) ≤ G.m := by exact_mod_cast G.hm
    rw [div_le_iff₀ hGm]; nlinarith
  rw [add_div] at hH1
  have f5 : Real.log (H.Zt t) ≤ (Real.log (G.Zt t) / G.m + e) * H.m := by
    rw [← div_le_iff₀ hHm]; linarith
  set lG := Real.log (G.Zt t) / G.m
  have f6 : (n:ℝ) * Real.log (H.Zt t) ≤ n * ((lG + e) * H.m) := by gcongr
  have fin : (Real.log β + Q * a * Real.log ((1+t)/2) - (a+3) * e) * (H.m * n) ≤ lG * (H.m * n) := by
    linarith
  exact le_of_mul_le_mul_right fin (by positivity)

/-- **Main bound.** -/
theorem hard_bound (hκ : 0 < κ) {β : ℝ} (hβ : 0 < β) (G : Sys a Q Δ κ)
    (hG : Nonempty (CalD G.q G.R G.C G.π (β^G.m))) :
    β^G.m ≤ Z G.q G.R G.C G.π (fun _ => (1:ℝ)) := by
  have h : ∀ t : ℝ, 0 < t → t < 1 → (β * ((1+t)/2)^(Q*a))^G.m ≤ Z G.q G.R G.C G.π (fun _ => t) := by
    intro t h0 h1
    have hs := soft_bound hκ hβ G hG h0 h1
    have hp := G.Zt_pos h0.le h1
    have hα : 0 < (1+t)/2 := by linarith
    have : Real.log ((β * ((1+t)/2)^(Q*a))^G.m) ≤ Real.log (G.Zt t) := by
      rw [Real.log_pow, Real.log_mul hβ.ne' (by positivity), Real.log_pow]; push_cast; exact hs
    exact (Real.log_le_log_iff (by positivity) hp).mp this
  have c1 : Filter.Tendsto (fun t : ℝ => (β * ((1+t)/2)^(Q*a))^G.m) (nhdsWithin 1 (Set.Iio 1)) (nhds (β^G.m)) := by
    have : Continuous fun t : ℝ => (β * ((1+t)/2)^(Q*a))^G.m := by fun_prop
    have := this.tendsto 1
    norm_num at this
    exact this.mono_left nhdsWithin_le_nhds
  have c2 := ((Z_cont G.q G.R G.C G.π).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
  refine le_of_tendsto_of_tendsto c1 c2 ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  exact h t ht.1 ht.2

end LiftStep

end PartL

section PartM
open Finset

namespace LiftStep

section Star
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma box_slice {A : Type*} [AddCommMonoid A] (n : ι → ℕ) (j : ι) (g : (ι → ℕ) → A) :
    ∑ k ∈ box n, g k = ∑ i ∈ range (n j + 1), ∑ k ∈ box (Function.update n j 0), g (Function.update k j i) := by
  rw [← sum_product']
  refine sum_nbij' (fun k => (k j, Function.update k j 0)) (fun p => Function.update p.2 j p.1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_box] at hk
    rw [mem_product, mem_range, mem_box]
    refine ⟨Nat.lt_succ_of_le (hk j), fun f => ?_⟩
    by_cases h : f = j
    · subst h; simp
    · simpa [h] using hk f
  · rintro ⟨i, k⟩ h
    rw [mem_product, mem_range, mem_box] at h
    rw [mem_box]; intro f
    by_cases hf : f = j
    · subst hf; simpa using Nat.lt_succ_iff.mp h.1
    · simpa [hf] using h.2 f
  · intro k _; simp
  · rintro ⟨i, k⟩ h
    rw [mem_product, mem_range, mem_box] at h
    have h0 : k j = 0 := by simpa using h.2 j
    have : Function.update k j 0 = k := by rw [← h0]; simp
    simp [this]
  · intro k _; simp

lemma rowpol_slice (n : ι → ℕ) (p : (ι → ℕ) → ℝ) (x : ι → ℂ) (j : ι) :
    rowpol n p x = pol (n j) (fun i => ∑ k ∈ box (Function.update n j 0), (p (Function.update k j i) : ℂ) *
      ∏ f ∈ univ.erase j, ((n f).choose (k f) * x f ^ k f)) (x j) := by
  unfold rowpol pol
  rw [box_slice n j]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ j)]
  have : ∏ f ∈ univ.erase j, (((n f).choose (Function.update k j i f) : ℂ) * x f ^ (Function.update k j i f))
      = ∏ f ∈ univ.erase j, (((n f).choose (k f) : ℂ) * x f ^ k f) :=
    prod_congr rfl fun f hf => by rw [Function.update_of_ne (ne_of_mem_erase hf)]
  rw [this, Function.update_self]; ring

/-- polar step in one coordinate of a multivariate array -/
lemma NV.polar {n : ι → ℕ} {p : (ι → ℕ) → ℝ} (h : NV n p) {j : ι} {m : ℕ} (hj : n j = m+1) {e : ℝ} (he : 0 < e) :
    NV (Function.update n j m) (fun k => p k + e * p (Function.update k j (k j + 1))) := by
  intro u hu x hx
  rw [rowpol_slice _ _ _ j]
  have h1 := polar_ne (u := u) (q := m) (p := fun i => ∑ k ∈ box (Function.update n j 0), (p (Function.update k j i) : ℂ) *
      ∏ f ∈ univ.erase j, ((n f).choose (k f) * x f ^ k f)) (fun z hz => by
        have := h u hu (Function.update x j z) (fun f => by
          by_cases hf : f = j
          · subst hf; simpa using hz
          · simpa [hf] using hx f)
        rw [rowpol_slice _ _ _ j, hj, Function.update_self] at this
        have aux : ∀ k : ι → ℕ, ∏ f ∈ univ.erase j, (((n f).choose (k f) : ℂ) * (Function.update x j z f) ^ k f)
            = ∏ f ∈ univ.erase j, (((n f).choose (k f) : ℂ) * x f ^ k f) := fun k =>
          prod_congr rfl fun f hf => by rw [Function.update_of_ne (ne_of_mem_erase hf)]
        simp only [aux] at this
        exact this) (hx j) (pos_mem_Hp hu he)
  rw [Function.update_self]
  convert h1 using 2
  funext i
  rw [Function.update_idem, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have : ∏ f ∈ univ.erase j, (((Function.update n j m f).choose (k f) : ℂ) * x f ^ k f)
      = ∏ f ∈ univ.erase j, ((n f).choose (k f) * x f ^ k f) :=
    prod_congr rfl fun f hf => by rw [Function.update_of_ne (ne_of_mem_erase hf)]
  rw [this]
  simp only [Function.update_self, Function.update_idem]
  push_cast; ring

/-- the array of `(∑ x)^M`, normalised with all degrees `M` -/
def sa (M : ℕ) (k : ι → ℕ) : ℝ := if ∑ i, k i = M then ∏ i, ((M - k i).factorial : ℝ) else 0

lemma sum_mem_Hp [Nonempty ι] {u : ℂ} {x : ι → ℂ} (hx : ∀ i, x i ∈ Hp u) : ∑ i, x i ∈ Hp u := by
  change 0 < Complex.re _
  rw [mul_sum, Complex.re_sum]
  exact sum_pos (fun i _ => hx i) univ_nonempty

lemma sa_base [Nonempty ι] (M : ℕ) : NV (fun _ : ι => M) (sa M) := by
  intro u hu x hx
  have key : (M.factorial : ℂ) * rowpol (fun _ : ι => M) (sa M) x
      = (M.factorial : ℂ)^(Fintype.card ι) * (∑ i, x i)^M := by
    rw [sum_pow_eq_sum_piAntidiag, mul_sum]
    unfold rowpol
    rw [mul_sum]
    symm
    have hsub : piAntidiag (univ : Finset ι) M ⊆ box fun _ : ι => M := by
      intro k hk
      rw [mem_piAntidiag] at hk
      rw [mem_box]; intro f
      rw [← hk.1]; exact single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ f)
    refine (sum_congr rfl fun k hk => ?_).trans (sum_subset hsub fun k _ hk => ?_)
    · have hs := (mem_piAntidiag.mp hk).1
      have hle : ∀ i, k i ≤ M := fun i => mem_box.mp (hsub hk) i
      simp only [sa, hs, ↓reduceIte]
      rw [prod_mul_distrib]
      have e1 : ((∏ i, (k i).factorial : ℕ) : ℂ) * Nat.multinomial univ k = M.factorial := by
        have := Nat.multinomial_spec univ k
        rw [hs] at this; exact_mod_cast this
      have e2 : (M.factorial : ℂ)^(Fintype.card ι) = (∏ i, ((k i).factorial : ℂ)) *
          ((∏ i, ((M - k i).factorial : ℂ)) * ∏ i, (M.choose (k i) : ℂ)) := by
        rw [← prod_mul_distrib, ← prod_mul_distrib]
        have : (M.factorial : ℂ)^(Fintype.card ι) = ∏ _i : ι, (M.factorial : ℂ) := by simp
        rw [this]
        refine prod_congr rfl fun i _ => ?_
        have := Nat.choose_mul_factorial_mul_factorial (hle i)
        rw [← this]; push_cast; ring
      push_cast at e1 ⊢
      rw [e2, ← e1]; ring
    · have hs : ¬ ∑ i, k i = M := fun h => hk (mem_piAntidiag.mpr ⟨h, fun i _ => mem_univ i⟩)
      simp [sa, hs]
  intro h0
  rw [h0, mul_zero] at key
  have h1 : (M.factorial : ℂ) ≠ 0 := by exact_mod_cast M.factorial_ne_zero
  have h2 : ∑ i, x i ≠ 0 := by
    intro h
    have : (0:ℂ) ∈ Hp u := h ▸ sum_mem_Hp hx
    have : 0 < Complex.re _ := this
    simp at this
  exact mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2) key.symm

/-- approximations of the truncated star which are nonvanishing -/
def Appr (M : ℕ) (n : ι → ℕ) : Prop :=
  ∃ A : ℝ → (ι → ℕ) → ℝ, (∀ k, Filter.Tendsto (fun e => A e k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (sa M k))) ∧
    (∀ e k, M ≤ ∑ i, k i → A e k = sa M k) ∧ ∀ e, 0 < e → NV n (A e)

lemma Appr.step {M : ℕ} {n : ι → ℕ} (h : Appr M n) {j : ι} {m : ℕ} (hj : n j = m+1) :
    Appr M (Function.update n j m) := by
  obtain ⟨A, h1, h2, h3⟩ := h
  refine ⟨fun e k => A e k + e * A e (Function.update k j (k j + 1)), ?_, ?_, fun e he => (h3 e he).polar hj he⟩
  · intro k
    have t : Filter.Tendsto (fun e : ℝ => e) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := nhdsWithin_le_nhds
    simpa using (h1 k).add (t.mul (h1 (Function.update k j (k j + 1))))
  · intro e k hk
    have hs : ∑ i, Function.update k j (k j + 1) i = ∑ i, k i + 1 := by
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase univ k (mem_univ j), Function.update_self,
        sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_erase hi) _ _]; ring
    have h0 : sa M (Function.update k j (k j + 1)) = 0 := by
      rw [sa, if_neg]; omega
    simp only []
    rw [h2 e k hk, h2 e _ (by omega), h0]; ring

lemma appr_all [Nonempty ι] (M : ℕ) : ∀ (d : ℕ) (n : ι → ℕ), (∀ i, n i ≤ M) → ∑ i, (M - n i) = d → Appr M n := by
  intro d
  induction d with
  | zero =>
    intro n hn hd
    have : n = fun _ => M := by
      funext i
      have := (sum_eq_zero_iff.mp hd) i (mem_univ i)
      have := hn i; omega
    rw [this]
    exact ⟨fun _ => sa M, fun k => tendsto_const_nhds, fun _ _ _ => rfl, fun _ _ => sa_base M⟩
  | succ d ih =>
    intro n hn hd
    obtain ⟨j, -, hj⟩ : ∃ j ∈ univ, M - n j ≠ 0 := by
      by_contra hc; push Not at hc
      rw [sum_eq_zero hc] at hd; omega
    have h1 := ih (Function.update n j (n j + 1)) (fun i => by
      by_cases hi : i = j
      · subst hi; simp; omega
      · simpa [hi] using hn i) (by
      rw [← add_sum_erase _ _ (mem_univ j)] at hd ⊢
      rw [Function.update_self, sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]]
      omega)
    have := h1.step (j := j) (m := n j) (by simp)
    simpa using this

open Polynomial in
/-- **The truncated star is nonvanishing.** -/
theorem star_ne [Nonempty ι] (M : ℕ) (n : ι → ℕ) (hn : ∀ i, n i ≤ M)
    (hex : ∃ k ∈ box n, ∑ i, k i = M) : NV n (sa M) := by
  intro u hu x hx
  obtain ⟨A, h1, h2, h3⟩ := appr_all M _ n hn rfl
  set T : ℝ := ∑ k ∈ box n, sa M k * ∏ i : ι, ((n i).choose (k i) : ℝ)
  have hsa : ∀ k : ι → ℕ, 0 ≤ sa M k := fun k => by unfold sa; split_ifs <;> positivity
  have hT : 0 < T := by
    obtain ⟨k, hk, hks⟩ := hex
    refine sum_pos' (fun k _ => mul_nonneg (hsa k) (by positivity)) ⟨k, hk, ?_⟩
    rw [sa, if_pos hks]
    refine mul_pos (prod_pos fun i _ => by positivity) (prod_pos fun i _ => ?_)
    exact_mod_cast Nat.choose_pos (mem_box.mp hk i)
  obtain ⟨j0, -, hj0⟩ := exists_min_image (univ : Finset ι) (fun i => (starRingEnd ℂ u * x i).re) univ_nonempty
  set δ := (starRingEnd ℂ u * x j0).re
  have hδ : 0 < δ := hx j0
  have hu0 : 0 < ‖u‖ := by
    have : u ≠ 0 := by rintro rfl; simp at hu
    positivity
  set U : ℝ → ℂ[X] := fun e => ∑ k ∈ box n, C (((A e k * ∏ i : ι, ((n i).choose (k i) : ℝ) : ℝ) : ℂ)) *
    ∏ i : ι, (X + C (x i))^(k i)
  have hmon : ∀ k : ι → ℕ, (∏ i, (X + C (x i))^(k i)).Monic := fun k =>
    monic_prod_of_monic _ _ fun i _ => (monic_X_add_C _).pow _
  have hdeg : ∀ k : ι → ℕ, (∏ i, (X + C (x i))^(k i)).natDegree = ∑ i, k i := fun k => by
    rw [natDegree_prod_of_monic _ _ fun i _ => (monic_X_add_C _).pow _]
    exact sum_congr rfl fun i _ => by rw [natDegree_pow, natDegree_X_add_C, mul_one]
  have big : ∀ e k, M < ∑ i, k i → A e k = 0 := fun e k h => by
    rw [h2 e k h.le, sa, if_neg h.ne']
  have Udeg : ∀ e, (U e).natDegree ≤ M := fun e => by
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    rcases le_or_gt (∑ i, k i) M with h | h
    · exact (natDegree_C_mul_le _ _).trans ((hdeg k).le.trans h)
    · rw [big e k h]; simp
  have Ucoef : ∀ e, (U e).coeff M = (T : ℂ) := fun e => by
    simp only [U, T, finset_sum_coeff, coeff_C_mul]
    push_cast
    refine sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy (∑ i, k i) M with h | h | h
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact h), sa, if_neg h.ne]; simp
    · have := (hmon k).coeff_natDegree
      rw [hdeg, h] at this
      rw [this, h2 e k h.ge]; simp
    · rw [big e k h, sa, if_neg h.ne']; simp
  have Uev : ∀ e s, (U e).eval s = rowpol n (A e) (fun i => x i + s) := fun e s => by
    simp only [U, rowpol, eval_finset_sum, eval_mul, eval_C, eval_prod, eval_pow, eval_add, eval_X]
    refine sum_congr rfl fun k _ => ?_
    rw [prod_mul_distrib]; push_cast
    simp only [add_comm s]; ring
  have low : ∀ e, 0 < e → T * (δ/‖u‖)^M ≤ ‖rowpol n (A e) x‖ := by
    intro e he
    have hU0 : (U e).coeff M ≠ 0 := by rw [Ucoef]; exact_mod_cast hT.ne'
    have hUne : U e ≠ 0 := by rintro h; rw [h] at hU0; simp at hU0
    have hnd : (U e).natDegree = M := le_antisymm (Udeg e) (le_natDegree_of_ne_zero hU0)
    have hroot : ∀ r ∈ (U e).roots, δ/‖u‖ ≤ ‖r‖ := by
      intro r hr
      by_contra hc
      push Not at hc
      rw [lt_div_iff₀ hu0] at hc
      have := h3 e he u hu (fun i => x i + r) (fun i => by
        change 0 < Complex.re _
        rw [mul_add, Complex.add_re]
        have a1 := hj0 i (mem_univ i)
        have a2 : -(‖u‖ * ‖r‖) ≤ (starRingEnd ℂ u * r).re := by
          have := Complex.abs_re_le_norm (starRingEnd ℂ u * r)
          rw [norm_mul, Complex.norm_conj] at this
          exact (abs_le.mp this).1
        have a3 : δ ≤ (starRingEnd ℂ u * x i).re := a1
        nlinarith)
      rw [← Uev] at this
      exact this ((mem_roots hUne).mp hr)
    have hsp := (IsAlgClosed.splits (U e)).eq_prod_roots
    have hcard : Multiset.card (U e).roots = M := by
      rw [← hnd]; exact (splits_iff_card_roots.mp (IsAlgClosed.splits (U e)))
    have hv : ‖(U e).eval 0‖ = T * ((U e).roots.map fun r => ‖r‖).prod := by
      conv_lhs => rw [hsp]
      have hm : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map fun x => ‖x‖).prod := fun m =>
        map_multiset_prod (normHom : ℂ →*₀ ℝ) m
      rw [eval_mul, eval_C, norm_mul, eval_multiset_prod, Multiset.map_map, hm, Multiset.map_map]
      congr 1
      · rw [leadingCoeff, hnd, Ucoef, Complex.norm_real, Real.norm_of_nonneg hT.le]
      · simp
    have hx0 : rowpol n (A e) x = (U e).eval 0 := by rw [Uev]; simp
    rw [hx0, hv]
    have gen : ∀ s : Multiset ℂ, (∀ r ∈ s, δ/‖u‖ ≤ ‖r‖) →
        (δ/‖u‖)^(Multiset.card s) ≤ (s.map fun r => ‖r‖).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons r s ih =>
        intro hs
        have a1 := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
        have a2 := hs r (Multiset.mem_cons_self _ _)
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
        gcongr
    have := gen _ hroot
    rw [hcard] at this
    gcongr
  have lim : Filter.Tendsto (fun e => ‖rowpol n (A e) x‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖rowpol n (sa M) x‖) := by
    refine Filter.Tendsto.norm ?_
    unfold rowpol
    refine tendsto_finset_sum _ fun k _ => Filter.Tendsto.mul_const _ ?_
    exact (Complex.continuous_ofReal.tendsto _).comp (h1 k)
  have := ge_of_tendsto lim (by filter_upwards [self_mem_nhdsWithin] with e he using low e he)
  have hp : 0 < T * (δ/‖u‖)^M := by positivity
  exact norm_pos_iff.mp (hp.trans_le this)

end Star
end LiftStep

end PartM

section PartN
open Finset

namespace LiftStep

section Base
variable {F V : Type} [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V]

lemma sum_box_fib {A : Type*} [CommRing A] (r : F → V) (n : F → ℕ) (g : ∀ v, ({f // r f = v} → ℕ) → A) :
    ∑ k ∈ box n, ∏ v, g v (fun f => k f.1) = ∏ v, ∑ j ∈ box (fun f : {f // r f = v} => n f.1), g v j := by
  rw [prod_univ_sum]
  refine sum_nbij' (fun k v f => k f.1) (fun p f => p (r f) ⟨f, rfl⟩) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_box] at hk
    rw [Fintype.mem_piFinset]; intro v; rw [mem_box]; exact fun f => hk f.1
  · intro p hp
    rw [Fintype.mem_piFinset] at hp
    rw [mem_box]; intro f
    exact mem_box.mp (hp (r f)) ⟨f, rfl⟩
  · intro k _; rfl
  · intro p _; funext v f; obtain ⟨f, rfl⟩ := f; rfl
  · intro k _; rfl

/-- fibre-sum indicator -/
def ind (r : F → V) (M : ℕ) (x : F → ℕ) : Prop := ∀ v, ∑ f : {f // r f = v}, x f.1 = M

instance (r : F → V) (M : ℕ) (x : F → ℕ) : Decidable (ind r M x) := by unfold ind; infer_instance

lemma ind_prod {A : Type*} [CommRing A] (r : F → V) (M : ℕ) (x : F → ℕ) (w : F → A) :
    (if ind r M x then ∏ f, w f else 0) =
      ∏ v, if ∑ f : {f // r f = v}, x f.1 = M then ∏ f : {f // r f = v}, w f.1 else 0 := by
  split_ifs with h
  · rw [← Fintype.prod_fiberwise r w]
    exact prod_congr rfl fun v _ => by rw [if_pos (h v)]
  · unfold ind at h; push Not at h
    obtain ⟨v, hv⟩ := h
    exact (prod_eq_zero (mem_univ v) (if_neg hv)).symm

open Polynomial in
lemma coeff_box {ι : Type} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (M : ℕ) (w : ι → ℕ → ℚ) :
    ∑ j ∈ box n, (if ∑ i, j i = M then ∏ i, w i (j i) else 0)
      = (∏ i, ∑ a ∈ range (n i + 1), C (w i a) * X ^ a : ℚ[X]).coeff M := by
  rw [prod_univ_sum, finset_sum_coeff]
  have hb : box n = Fintype.piFinset fun i => range (n i + 1) := by
    ext k; rw [mem_box, Fintype.mem_piFinset]; simp [Nat.lt_succ_iff]
  rw [hb]
  refine sum_congr rfl fun k _ => ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← map_prod, coeff_C_mul, coeff_X_pow]
  by_cases h : ∑ i, k i = M
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

open Polynomial in
lemma gen (r : F → V) (n : F → ℕ) (M : ℕ) (w : F → ℕ → ℚ) :
    ∑ x ∈ box n, (if ind r M x then ∏ f, w f (x f) else 0)
      = ∏ v, (∏ f : {f // r f = v}, ∑ a ∈ range (n f.1 + 1), C (w f.1 a) * X ^ a : ℚ[X]).coeff M := by
  simp_rw [← coeff_box]
  rw [← sum_box_fib r n (fun v j => if ∑ i, j i = M then ∏ i, w i.1 (j i) else 0)]
  exact sum_congr rfl fun x _ => ind_prod r M x _

open Polynomial in
lemma binom_poly (b : ℕ) : (∑ a ∈ range (b+1), C ((b.choose a : ℕ) : ℚ) * X ^ a : ℚ[X]) = (1 + X)^b := by
  rw [add_comm (1 : ℚ[X]) X, add_pow]
  refine sum_congr rfl fun a _ => ?_
  simp [mul_comm]

/-- total mass -/
lemma vand (r : F → V) (b : F → ℕ) (N M : ℕ) (hb : ind r N b) :
    ∑ x ∈ box b, (if ind r M x then ∏ f, (((b f).choose (x f) : ℕ) : ℚ) else 0) = (N.choose M : ℚ)^(Fintype.card V) := by
  rw [gen r b M (fun f a => (((b f).choose a : ℕ) : ℚ))]
  simp_rw [binom_poly, prod_pow_eq_pow_sum]
  rw [prod_congr rfl fun v _ => by rw [hb v, Polynomial.coeff_one_add_X_pow]]
  simp

open Polynomial in
/-- one-coordinate marginal -/
lemma vand1 (r : F → V) (b : F → ℕ) (N M : ℕ) (hb : ind r N b) (f0 : F) (i : ℕ) (hi : i ≤ b f0) (hiM : i ≤ M) :
    (∑ x ∈ box b, if x f0 = i then (if ind r M x then ∏ f, (((b f).choose (x f) : ℕ) : ℚ) else 0) else 0) * (N.choose M : ℚ)
      = (N.choose M : ℚ)^(Fintype.card V) * ((b f0).choose i * (N - b f0).choose (M - i)) := by
  set w : F → ℕ → ℚ := fun f a => if f = f0 ∧ a ≠ i then 0 else (((b f).choose a : ℕ) : ℚ)
  have e : ∀ x : F → ℕ, (if x f0 = i then (if ind r M x then ∏ f, (((b f).choose (x f) : ℕ) : ℚ) else 0) else 0)
      = if ind r M x then ∏ f, w f (x f) else 0 := by
    intro x
    by_cases h : x f0 = i
    · rw [if_pos h]
      congr 1
      refine prod_congr rfl fun f _ => ?_
      simp only [w]
      rw [if_neg]; rintro ⟨rfl, h2⟩; exact h2 h
    · rw [if_neg h]
      have : ∏ f, w f (x f) = 0 := prod_eq_zero (mem_univ f0) (by simp [w, h])
      rw [this]; simp
  simp_rw [e]
  rw [gen r b M w]
  have P1 : ∀ f, f ≠ f0 → (∑ a ∈ range (b f + 1), C (w f a) * X ^ a : ℚ[X]) = (1+X)^(b f) := fun f hf => by
    rw [← binom_poly]; exact sum_congr rfl fun a _ => by simp [w, hf]
  have P0 : (∑ a ∈ range (b f0 + 1), C (w f0 a) * X ^ a : ℚ[X]) = C (((b f0).choose i : ℕ) : ℚ) * X ^ i := by
    rw [sum_eq_single i]
    · simp [w]
    · intro a _ ha; simp [w, ha]
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hi)) h
  rw [← mul_prod_erase univ _ (mem_univ (r f0))]
  have h1 : ∏ v ∈ univ.erase (r f0), (∏ f : {f // r f = v}, ∑ a ∈ range (b f.1 + 1), C (w f.1 a) * X ^ a : ℚ[X]).coeff M
      = (N.choose M : ℚ)^(Fintype.card V - 1) := by
    rw [prod_congr rfl fun v hv => by
      rw [prod_congr rfl fun f _ => P1 f.1 (fun h => ne_of_mem_erase hv (by rw [← h, f.2])),
        prod_pow_eq_pow_sum, hb v, coeff_one_add_X_pow]]
    rw [prod_const, card_erase_of_mem (mem_univ _), card_univ]
  have h2 : (∏ f : {f // r f = r f0}, ∑ a ∈ range (b f.1 + 1), C (w f.1 a) * X ^ a : ℚ[X]).coeff M
      = (b f0).choose i * (N - b f0).choose (M - i) := by
    rw [← mul_prod_erase univ _ (mem_univ (⟨f0, rfl⟩ : {f // r f = r f0})), P0,
      prod_congr rfl fun f hf => P1 f.1 (fun h => ne_of_mem_erase hf (Subtype.ext h)), prod_pow_eq_pow_sum]
    have : ∑ f ∈ univ.erase (⟨f0, rfl⟩ : {f // r f = r f0}), b f.1 = N - b f0 := by
      have := hb (r f0)
      rw [← add_sum_erase _ _ (mem_univ (⟨f0, rfl⟩ : {f // r f = r f0}))] at this
      simp only [] at this; omega
    rw [this, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos hiM, coeff_one_add_X_pow]
  rw [h1, h2]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r f0⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero this.ne'
  rw [hc, Nat.succ_sub_one, pow_succ]; ring

lemma ex_sum (s : Finset F) (n : F → ℕ) : ∀ M, M ≤ ∑ f ∈ s, n f → ∃ k : F → ℕ, (∀ f, k f ≤ n f) ∧ ∑ f ∈ s, k f = M := by
  induction s using Finset.induction_on with
  | empty => intro M h; exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simpa using h.antisymm (by simp) |>.symm⟩
  | insert a s ha ih =>
    intro M h
    rw [sum_insert ha] at h
    obtain ⟨k, h1, h2⟩ := ih (M - min M (n a)) (by omega)
    refine ⟨Function.update k a (min M (n a)), fun f => ?_, ?_⟩
    · by_cases hf : f = a
      · subst hf; simp
      · simpa [hf] using h1 f
    · have e : ∑ f ∈ s, Function.update k a (min M (n a)) f = ∑ f ∈ s, k f :=
        sum_congr rfl fun f hf => Function.update_of_ne (ne_of_mem_of_not_mem hf ha) _ _
      rw [sum_insert ha, Function.update_self, e, h2]
      omega

lemma fib_sum (r : F → V) (v : V) (x : F → ℕ) : ∑ f : {f // r f = v}, x f.1 = ∑ f ∈ univ.filter (fun f => r f = v), x f :=
  (sum_subtype _ (fun f => by simp) x).symm

/-- feasible configuration with prescribed value -/
lemma ex_conf (r : F → V) (b : F → ℕ) (M M' : ℕ) (hb : ind r (M+M') b) (f0 : F) (i : ℕ) (h1 : i ≤ b f0) (h2 : i ≤ M)
    (h3 : b f0 - M' ≤ i) : ∃ x : F → ℕ, (∀ f, x f ≤ b f) ∧ ind r M x ∧ x f0 = i := by
  have H : ∀ v, ∃ k : F → ℕ, (∀ f, k f ≤ b f) ∧ ∑ f ∈ univ.filter (fun f => r f = v), k f = M ∧ (v = r f0 → k f0 = i) := by
    intro v
    have hv := hb v
    rw [fib_sum] at hv
    by_cases h : v = r f0
    · have hm : f0 ∈ univ.filter (fun f => r f = v) := by simp [h]
      rw [← add_sum_erase _ _ hm] at hv
      obtain ⟨k, k1, k2⟩ := ex_sum ((univ.filter (fun f => r f = v)).erase f0) b (M - i) (by omega)
      refine ⟨Function.update k f0 i, fun f => ?_, ?_, fun _ => by simp⟩
      · by_cases hf : f = f0
        · subst hf; simpa using h1
        · simpa [hf] using k1 f
      · rw [← add_sum_erase _ _ hm, Function.update_self,
          sum_congr rfl fun f hf => Function.update_of_ne (ne_of_mem_erase hf) _ _, k2]; omega
    · obtain ⟨k, k1, k2⟩ := ex_sum (univ.filter (fun f => r f = v)) b M (by omega)
      exact ⟨k, k1, k2, fun h' => absurd h' h⟩
  choose K k1 k2 k3 using H
  refine ⟨fun f => K (r f) f, fun f => k1 _ f, fun v => ?_, k3 _ rfl⟩
  rw [fib_sum r v (fun f => K (r f) f), ← k2 v]
  exact sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]

lemma window (r : F → V) (b : F → ℕ) (M M' : ℕ) (hb : ind r (M+M') b) {x : F → ℕ} (hx : ∀ f, x f ≤ b f)
    (h : ind r M x) (f : F) : b f - M' ≤ x f ∧ x f ≤ M := by
  have h1 := h (r f)
  have h2 := hb (r f)
  rw [← add_sum_erase _ _ (mem_univ (⟨f, rfl⟩ : {g // r g = r f}))] at h1 h2
  have h3 : ∑ g ∈ univ.erase (⟨f, rfl⟩ : {g // r g = r f}), x g.1 ≤ ∑ g ∈ univ.erase (⟨f, rfl⟩ : {g // r g = r f}), b g.1 :=
    sum_le_sum fun g _ => hx g.1
  simp only [] at h1 h2
  omega

lemma cap_le {r : F → V} {b : F → ℕ} {N : ℕ} (hb : ind r N b) (f : F) : b f ≤ N := by
  rw [← hb (r f)]
  exact single_le_sum (f := fun g : {g // r g = r f} => b g.1) (fun _ _ => Nat.zero_le _) (mem_univ ⟨f, rfl⟩)

end Base
end LiftStep

end PartN

section PartO
open Finset

namespace LiftStep

section Conf
variable {F V : Type} [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V]

def lo (M' b : ℕ) : ℕ := b - M'
def qq (M M' b : ℕ) : ℕ := min b M - (b - M')

lemma qq_symm {M M' b : ℕ} (h : b ≤ M + M') : qq M' M b = qq M M' b := by unfold qq; omega

/-- local weight -/
noncomputable def al (M b x : ℕ) : ℝ := ((min b M).choose x : ℝ) * ((M - x).factorial : ℝ)

/-- row array in the common window frame -/
noncomputable def RR (r : F → V) (b : F → ℕ) (M M' : ℕ) (k : F → ℕ) : ℝ :=
  if ind r M (fun f => lo M' (b f) + k f) then
    ∏ f, al M (b f) (lo M' (b f) + k f) / ((qq M M' (b f)).choose (k f) : ℝ) else 0

lemma RR_loc (r : F → V) (b : F → ℕ) (M M' : ℕ) : Loc r (RR r b M M') := by
  refine ⟨fun v k => if ∑ f : {f // r f = v}, (lo M' (b f.1) + k f.1) = M then
    ∏ f : {f // r f = v}, al M (b f.1) (lo M' (b f.1) + k f.1) / ((qq M M' (b f.1)).choose (k f.1) : ℝ) else 0, ?_, ?_⟩
  · intro v k k' h
    have : ∀ f : {f // r f = v}, k f.1 = k' f.1 := fun f => h f.1 f.2
    simp only [this]
  · intro k; exact ind_prod r M _ _

lemma al_pos {M b x : ℕ} (h : x ≤ min b M) : 0 < al M b x :=
  mul_pos (by exact_mod_cast Nat.choose_pos h) (by positivity)

lemma RR_nn (r : F → V) (b : F → ℕ) (M M' : ℕ) (k : F → ℕ) : 0 ≤ RR r b M M' k := by
  unfold RR al; split_ifs <;> positivity

lemma RR_pos {r : F → V} {b : F → ℕ} {M M' : ℕ} (hb : ind r (M+M') b) {x : F → ℕ} (hx : ∀ f, x f ≤ b f)
    (h : ind r M x) : (fun f => x f - lo M' (b f)) ∈ box (fun f => qq M M' (b f)) ∧
      0 < RR r b M M' (fun f => x f - lo M' (b f)) := by
  have hw := window r b M M' hb hx h
  have e : (fun f => lo M' (b f) + (x f - lo M' (b f))) = x := by funext f; have := hw f; unfold lo; omega
  have hq : ∀ f, x f - lo M' (b f) ≤ qq M M' (b f) := fun f => by
    have := hw f; have := hx f; unfold qq lo; omega
  refine ⟨mem_box.mpr hq, ?_⟩
  have e' : ∀ f, lo M' (b f) + (x f - lo M' (b f)) = x f := fun f => congrFun e f
  unfold RR
  simp only [e']
  rw [if_pos h]
  refine prod_pos fun f _ => div_pos (al_pos (le_min (hx f) (hw f).2)) ?_
  exact_mod_cast Nat.choose_pos (hq f)

lemma RR_sup {r : F → V} {b : F → ℕ} {M M' : ℕ} (hb : ind r (M+M') b) : Sup (fun f => qq M M' (b f)) (RR r b M M') := by
  have ext : ∀ f, ∀ i ≤ qq M M' (b f), ∃ k ∈ box (fun f => qq M M' (b f)), k f = i ∧ 0 < RR r b M M' k := by
    intro f i hi
    have hN := cap_le hb f
    obtain ⟨x, x1, x2, x3⟩ := ex_conf r b M M' hb f (lo M' (b f) + i) (by unfold qq lo at *; omega)
      (by unfold qq lo at *; omega) (by unfold lo; omega)
    obtain ⟨h1, h2⟩ := RR_pos hb x1 x2
    exact ⟨_, h1, by simp [x3], h2⟩
  refine ⟨RR_nn r b M M', ?_, ext⟩
  have : ∃ x : F → ℕ, (∀ f, x f ≤ b f) ∧ ind r M x := by
    choose K k1 k2 using fun v => ex_sum (univ.filter (fun f => r f = v)) b M (by
      have := hb v; rw [fib_sum] at this; omega)
    refine ⟨fun f => K (r f) f, fun f => k1 _ f, fun v => ?_⟩
    rw [fib_sum r v (fun f => K (r f) f), ← k2 v]
    exact sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]
  obtain ⟨x, x1, x2⟩ := this
  exact ⟨_, RR_pos hb x1 x2⟩

/-- change of frame -/
lemma sum_frame {A : Type*} [AddCommMonoid A] (n l : F → ℕ) (hl : ∀ f, l f ≤ n f) (G : (F → ℕ) → A)
    (h0 : ∀ x ∈ box n, (∃ f, x f < l f) → G x = 0) :
    ∑ k ∈ box (fun f => n f - l f), G (fun f => l f + k f) = ∑ x ∈ box n, G x := by
  symm
  rw [← sum_filter_add_sum_filter_not (box n) (fun x => ∀ f, l f ≤ x f)]
  rw [sum_eq_zero (s := (box n).filter fun x => ¬ ∀ f, l f ≤ x f) fun x hx => by
    rw [mem_filter] at hx
    have := hx.2; push Not at this
    exact h0 x hx.1 this, add_zero]
  refine sum_nbij' (fun x f => x f - l f) (fun k f => l f + k f) ?_ ?_ ?_ ?_ ?_
  · intro x hx; rw [mem_filter, mem_box] at hx
    rw [mem_box]; intro f; have := hx.1 f; have := hx.2 f; omega
  · intro k hk; rw [mem_box] at hk
    rw [mem_filter, mem_box]
    exact ⟨fun f => by beta_reduce; have := hk f; have := hl f; beta_reduce at *; omega, fun f => by beta_reduce; omega⟩
  · intro x hx; rw [mem_filter] at hx; funext f; have := hx.2 f; beta_reduce; omega
  · intro k _; funext f; beta_reduce; omega
  · intro x hx; rw [mem_filter] at hx; congr 1; funext f; have := hx.2 f; beta_reduce; omega

lemma ne_zero_Hp {u z : ℂ} (h : z ∈ Hp u) : z ≠ 0 := by
  rintro rfl
  have : 0 < Complex.re _ := h
  simp at this

lemma RR_nv {r : F → V} {b : F → ℕ} {M M' : ℕ} (hb : ind r (M+M') b) (hM : 0 < M) :
    NV (fun f => qq M M' (b f)) (RR r b M M') := by
  intro u hu z hz
  set n : F → ℕ := fun f => min (b f) M
  have hN := cap_le hb
  have hS : ∀ v, rowpol (fun f : {f // r f = v} => n f.1) (sa M) (fun f => z f.1) ≠ 0 := by
    intro v
    haveI : Nonempty {f // r f = v} := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      have := hb v
      rw [univ_eq_empty, sum_empty] at this; omega
    refine star_ne M _ (fun f => min_le_right _ _) ?_ u hu _ (fun f => hz f.1)
    obtain ⟨k, hk, hkp⟩ := (RR_sup hb).ex
    have hi : ind r M (fun f => lo M' (b f) + k f) := by
      by_contra hc; rw [RR, if_neg hc] at hkp; exact lt_irrefl _ hkp
    refine ⟨fun f => lo M' (b f.1) + k f.1, mem_box.mpr fun f => ?_, hi v⟩
    have := mem_box.mp hk f.1
    have := hN f.1
    simp only [n, qq, lo] at *; omega
  have key : (∏ f, z f ^ (lo M' (b f))) * rowpol (fun f => qq M M' (b f)) (RR r b M M') z
      = ∏ v, rowpol (fun f : {f // r f = v} => n f.1) (sa M) (fun f => z f.1) := by
    unfold rowpol
    rw [← sum_box_fib r n (fun v j => (sa M j : ℂ) * ∏ i : {f // r f = v}, ((n i.1).choose (j i) * z i.1 ^ j i))]
    have e1 : ∀ x : F → ℕ, ∏ v, ((sa M (fun f : {f // r f = v} => x f.1) : ℂ) * ∏ i : {f // r f = v}, ((n i.1).choose (x i.1) * z i.1 ^ x i.1))
        = if ind r M x then ∏ f, ((al M (b f) (x f) : ℂ) * z f ^ x f) else 0 := by
      intro x
      rw [ind_prod]
      refine prod_congr rfl fun v _ => ?_
      unfold sa
      split_ifs with h
      · push_cast; rw [← prod_mul_distrib]
        refine prod_congr rfl fun f _ => ?_
        simp only [al, n]; push_cast; ring
      · simp
    simp_rw [e1]
    rw [← sum_frame n (fun f => lo M' (b f)) (fun f => by have := hN f; simp only [n, lo]; omega)
      (fun x => if ind r M x then ∏ f, ((al M (b f) (x f) : ℂ) * z f ^ x f) else 0)
      (fun x hx ⟨f, hf⟩ => if_neg fun h => by
        have := (window r b M M' hb (fun f => (mem_box.mp hx f).trans (min_le_left _ _)) h f).1
        simp only [lo] at hf; omega)]
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    unfold RR
    split_ifs with h
    · push_cast
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun f _ => ?_
      have : ((qq M M' (b f)).choose (k f) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (mem_box.mp hk f)).ne'
      rw [pow_add]; field_simp
    · simp
  intro h0
  rw [h0, mul_zero] at key
  exact prod_ne_zero_iff.mpr (fun v _ => hS v) key.symm

end Conf

section Rev
variable {F V : Type} [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V]

def rv (q : F → ℕ) (k : F → ℕ) : F → ℕ := fun f => q f - k f

lemma rv_mem (q k : F → ℕ) : rv q k ∈ box q := mem_box.mpr fun f => Nat.sub_le _ _
lemma rv_rv {q k : F → ℕ} (h : k ∈ box q) : rv q (rv q k) = k := by
  funext f; have := mem_box.mp h f; simp only [rv]; omega

lemma sum_rv {A : Type*} [AddCommMonoid A] (q : F → ℕ) (G : (F → ℕ) → A) :
    ∑ k ∈ box q, G (rv q k) = ∑ k ∈ box q, G k :=
  sum_nbij' (rv q) (rv q) (fun k _ => rv_mem q k) (fun k _ => rv_mem q k) (fun _ h => rv_rv h) (fun _ h => rv_rv h) fun _ _ => rfl

lemma Sup.rev {q : F → ℕ} {R} (h : Sup q R) : Sup q (fun k => R (rv q k)) := by
  refine ⟨fun k => h.nn _, ?_, ?_⟩
  · obtain ⟨k, h1, h2⟩ := h.ex
    exact ⟨rv q k, rv_mem q k, by simpa only [rv_rv h1] using h2⟩
  · intro f i hi
    obtain ⟨k, h1, h2, h3⟩ := h.ext f (q f - i) (Nat.sub_le _ _)
    exact ⟨rv q k, rv_mem q k, by simp only [rv]; omega, by simpa only [rv_rv h1] using h3⟩

lemma Loc.rev {r : F → V} {R} (q : F → ℕ) (h : Loc r R) : Loc r (fun k => R (rv q k)) := by
  obtain ⟨ρ, h1, h2⟩ := h
  exact ⟨fun v k => ρ v (rv q k), fun v k k' hk => h1 v _ _ fun f hf => by simp only [rv, hk f hf], fun k => h2 _⟩

lemma NV.rev {q : F → ℕ} {R} (h : NV q R) : NV q (fun k => R (rv q k)) := by
  intro u hu y hy
  have hy0 : ∀ f, y f ≠ 0 := fun f => ne_zero_Hp (hy f)
  have h1 := h (starRingEnd ℂ u) (by simpa using hu) (fun f => (y f)⁻¹) (fun f => by
    have a : 0 < (starRingEnd ℂ u * y f).re := hy f
    change 0 < (starRingEnd ℂ (starRingEnd ℂ u) * (y f)⁻¹).re
    rw [Complex.conj_conj, Complex.inv_def, ← mul_assoc, Complex.re_mul_ofReal]
    have e : (u * starRingEnd ℂ (y f)).re = (starRingEnd ℂ u * y f).re := by
      simp [Complex.mul_re]
    rw [e]
    exact mul_pos a (inv_pos.mpr (Complex.normSq_pos.mpr (hy0 f))))
  have key : rowpol q (fun k => R (rv q k)) y = (∏ f, y f ^ q f) * rowpol q R (fun f => (y f)⁻¹) := by
    unfold rowpol
    rw [← sum_rv q (fun k => ((R k : ℝ) : ℂ) * ∏ f, (((q f).choose (k f) : ℂ) * ((y f)⁻¹) ^ k f)), mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_left_comm, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun f _ => ?_
    have hf := mem_box.mp hk f
    simp only [rv]
    rw [Nat.choose_symm hf, inv_pow]
    have : y f ^ q f = y f ^ k f * y f ^ (q f - k f) := by rw [← pow_add]; congr 1; omega
    rw [this]
    have := pow_ne_zero (q f - k f) (hy0 f)
    field_simp
  rw [key]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun f _ => pow_ne_zero _ (hy0 f)) h1

end Rev
end LiftStep

end PartO

section PartP
open Finset

namespace LiftStep

section Cal
variable {F V W : Type} [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

lemma sum_win {A : Type*} [AddCommMonoid A] {r : F → V} {b : F → ℕ} {M M' : ℕ} (hb : ind r (M+M') b)
    (G : (F → ℕ) → A) (h0 : ∀ x, ¬ ind r M x → G x = 0) :
    ∑ k ∈ box (fun f => qq M M' (b f)), G (fun f => lo M' (b f) + k f) = ∑ x ∈ box b, G x := by
  have hN := cap_le hb
  have h1 := sum_frame (fun f => min (b f) M) (fun f => lo M' (b f)) (fun f => by have := hN f; simp only [lo]; omega)
    G (fun x hx ⟨f, hf⟩ => h0 x fun h => by
        have := (window r b M M' hb (fun f => (mem_box.mp hx f).trans (min_le_left _ _)) h f).1
        simp only [lo] at hf; omega)
  refine Eq.trans h1 (sum_subset (fun x hx => mem_box.mpr fun f => (mem_box.mp hx f).trans (min_le_left _ _)) ?_)
  intro x hx hx'
  refine h0 x fun h => hx' (mem_box.mpr fun f => le_min (mem_box.mp hx f) ?_)
  exact (window r b M M' hb (mem_box.mp hx) h f).2

def mu (r : F → V) (b : F → ℕ) (M M' : ℕ) (k : F → ℕ) : ℚ :=
  (if ind r M (fun f => lo M' (b f) + k f) then ∏ f, (((b f).choose (lo M' (b f) + k f) : ℕ) : ℚ) else 0)
    / ((M+M').choose M : ℚ)^(Fintype.card V)

lemma chN (M M' : ℕ) : (0:ℚ) < ((M+M').choose M : ℚ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)

lemma mu_nn (r : F → V) (b : F → ℕ) (M M' : ℕ) (k) : 0 ≤ mu r b M M' k := by
  unfold mu; split_ifs <;> positivity

lemma mu_sum {r : F → V} {b : F → ℕ} {M M' : ℕ} (hb : ind r (M+M') b) :
    ∑ k ∈ box (fun f => qq M M' (b f)), mu r b M M' k = 1 := by
  unfold mu
  rw [← sum_div, sum_win hb (fun x => if ind r M x then ∏ f, (((b f).choose (x f) : ℕ) : ℚ) else 0) (fun x h => if_neg h),
    vand r b (M+M') M hb]
  exact div_self (pow_ne_zero _ (chN M M').ne')

lemma mu_marg {r : F → V} {b : F → ℕ} {M M' : ℕ} (hb : ind r (M+M') b) (f : F) (i : ℕ) (hi : i ≤ qq M M' (b f)) :
    ∑ k ∈ box (fun f => qq M M' (b f)), (if k f = i then mu r b M M' k else 0)
      = ((b f).choose (lo M' (b f) + i) : ℚ) * ((M + M' - b f).choose (M - (lo M' (b f) + i))) / ((M+M').choose M) := by
  have hN := cap_le hb f
  have h1 := sum_win hb (fun x => if x f = lo M' (b f) + i then
    (if ind r M x then ∏ f, (((b f).choose (x f) : ℕ) : ℚ) else 0) else 0) (fun x h => by simp [h])
  have h2 := vand1 r b (M+M') M hb f (lo M' (b f) + i) (by unfold qq lo at *; omega) (by unfold qq lo at *; omega)
  rw [← h1] at h2
  have hC := (chN M M').ne'
  have e : ∀ k : F → ℕ, (if k f = i then mu r b M M' k else 0) = (if lo M' (b f) + k f = lo M' (b f) + i then
    (if ind r M (fun f => lo M' (b f) + k f) then ∏ f, (((b f).choose (lo M' (b f) + k f) : ℕ) : ℚ) else 0) else 0)
      / ((M+M').choose M : ℚ)^(Fintype.card V) := by
    intro k
    simp only [Nat.add_left_cancel_iff]
    split_ifs with h h' <;> simp [mu, *]
  rw [sum_congr rfl fun k _ => e k, ← sum_div, div_eq_div_iff (pow_ne_zero _ hC) hC]
  rw [h2]; ring

noncomputable def uu (M M' b i : ℕ) : ℝ :=
  (b.choose (lo M' b + i) : ℝ) * ((qq M M' b).choose i : ℝ) / al M b (lo M' b + i)

lemma win_le {M M' b i : ℕ} (hN : b ≤ M + M') (hi : i ≤ qq M M' b) : lo M' b + i ≤ min b M := by
  unfold qq lo at *; omega

lemma uu_pos {M M' b i : ℕ} (hN : b ≤ M + M') (hi : i ≤ qq M M' b) : 0 < uu M M' b i := by
  have := win_le hN hi
  refine div_pos (mul_pos ?_ ?_) (al_pos this)
  · exact_mod_cast Nat.choose_pos (this.trans (min_le_left _ _))
  · exact_mod_cast Nat.choose_pos hi

lemma RR_uu {r : F → V} {b : F → ℕ} {M M' : ℕ} (hb : ind r (M+M') b) (k : F → ℕ)
    (hk : k ∈ box (fun f => qq M M' (b f))) :
    RR r b M M' k * ∏ f, uu M M' (b f) (k f) = ((M+M').choose M : ℝ)^(Fintype.card V) * (mu r b M M' k : ℚ) := by
  have hC : ((M+M').choose M : ℝ) ≠ 0 := by exact_mod_cast (chN M M').ne'
  unfold RR mu
  split_ifs with h
  · push_cast
    rw [← prod_mul_distrib, mul_div_cancel₀ _ (pow_ne_zero _ hC)]
    refine prod_congr rfl fun f _ => ?_
    have hf := mem_box.mp hk f
    have h1 := (al_pos (win_le (cap_le hb f) hf)).ne'
    have h2 : ((qq M M' (b f)).choose (k f) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hf).ne'
    unfold uu; field_simp
  · simp

noncomputable def kap (M M' b : ℕ) : ℝ :=
  ((min b M).factorial * (min b M').factorial * (M+M'-b).factorial : ℝ) / ((qq M M' b).factorial * b.factorial)

lemma kap_pos (M M' b : ℕ) : 0 < kap M M' b := by unfold kap; positivity

lemma loc_id {M M' b k : ℕ} (hN : b ≤ M + M') (hk : k ≤ qq M M' b) :
    al M b (lo M' b + k) * al M' b (b - (lo M' b + k)) * ((M+M'-b).choose (M - (lo M' b + k)) : ℝ)
      = kap M M' b * (b.choose (lo M' b + k)) * ((qq M M' b).choose k) := by
  have hx := win_le hN hk
  obtain ⟨x, hxe⟩ : ∃ x, x = lo M' b + k := ⟨_, rfl⟩
  rw [← hxe] at hx ⊢
  have a1 := Nat.choose_mul_factorial_mul_factorial hx
  have a2 := Nat.choose_mul_factorial_mul_factorial (n := min b M') (k := b - x) (by unfold lo at hxe; omega)
  have a3 := Nat.choose_mul_factorial_mul_factorial (n := M+M'-b) (k := M - x) (by unfold lo at hxe; omega)
  have a4 := Nat.choose_mul_factorial_mul_factorial (n := b) (k := x) (by omega)
  have a5 := Nat.choose_mul_factorial_mul_factorial hk
  rw [show M+M'-b-(M-x) = M' - (b-x) by unfold lo at hxe; omega] at a3
  rw [show min b M' - (b-x) = k by unfold lo at hxe; unfold qq at hk; omega] at a2
  rw [show qq M M' b - k = min b M - x by unfold lo at hxe; unfold qq at *; omega] at a5
  unfold kap al
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  have a1' := congrArg (Nat.cast (R := ℝ)) a1
  have a2' := congrArg (Nat.cast (R := ℝ)) a2
  have a3' := congrArg (Nat.cast (R := ℝ)) a3
  have a4' := congrArg (Nat.cast (R := ℝ)) a4
  have a5' := congrArg (Nat.cast (R := ℝ)) a5
  push_cast at a1' a2' a3' a4' a5'
  rw [← a1', ← a2', ← a3', ← a4', ← a5']; ring

lemma ind_compl {s : F → W} {b : F → ℕ} {M M' : ℕ} (hb : ind s (M+M') b) {x : F → ℕ} (hx : ∀ f, x f ≤ b f) :
    ind s M' (fun f => b f - x f) ↔ ind s M x := by
  refine forall_congr' fun v => ?_
  have h1 := hb v
  have : ∑ f : {f // s f = v}, (b f.1 - x f.1) + ∑ f : {f // s f = v}, x f.1 = M + M' := by
    rw [← sum_add_distrib, ← h1]; exact sum_congr rfl fun f _ => Nat.sub_add_cancel (hx f.1)
  constructor <;> intro h <;> beta_reduce at h ⊢ <;> omega

lemma ind_comm' {s : F → W} {b : F → ℕ} {M M' : ℕ} (hb : ind s (M+M') b) : ind s (M'+M) b := by rwa [Nat.add_comm]

/-- the calibration of the base system -/
noncomputable def cal (r : F → V) (s : F → W) (b : F → ℕ) (M M' : ℕ) (hr : ind r (M+M') b) (hs : ind s (M+M') b) :
    CalD (fun f => qq M M' (b f)) (RR r b M M') (fun l => RR s b M' M (rv (fun f => qq M M' (b f)) l)) 1
      (((M+M').choose M : ℝ)^(Fintype.card V) * ((M+M').choose M : ℝ)^(Fintype.card W)
        * ∏ f, (kap M M' (b f) / ((M+M').choose M : ℝ))) := by
  have hN := cap_le hr
  have hN' : ∀ f, b f ≤ M' + M := fun f => by have := hN f; omega
  have hs' := ind_comm' hs
  have hq : (fun f => qq M' M (b f)) = fun f => qq M M' (b f) := funext fun f => qq_symm (hN f)
  have hC : (0:ℝ) < ((M+M').choose M : ℝ) := by exact_mod_cast chN M M'
  have hCe : (M'+M).choose M' = (M+M').choose M := by
    rw [Nat.add_comm M' M]; exact (Nat.choose_symm_add).symm
  refine
  { μ := mu r b M M'
    ν := fun l => mu s b M' M (rv (fun f => qq M M' (b f)) l)
    u := fun f i => uu M M' (b f) i
    w := fun f i => uu M' M (b f) (qq M M' (b f) - i)
    AR := ((M+M').choose M : ℝ)^(Fintype.card V)
    AC := ((M+M').choose M : ℝ)^(Fintype.card W)
    lam := fun f => kap M M' (b f) / ((M+M').choose M : ℝ)
    μ0 := mu_nn r b M M'
    ν0 := fun l => mu_nn s b M' M _
    μ1 := mu_sum hr
    ν1 := ?_
    marg := ?_
    uR := RR_uu hr
    wC := ?_
    u0 := fun f i hi => uu_pos (hN f) hi
    w0 := fun f i hi => uu_pos (hN' f) (by rw [qq_symm (hN f)]; exact Nat.sub_le _ _)
    link := ?_
    AR0 := pow_pos hC _
    AC0 := pow_pos hC _
    lam0 := fun f => div_pos (kap_pos _ _ _) hC
    B0 := mul_pos (mul_pos (pow_pos hC _) (pow_pos hC _)) (prod_pos fun f _ => div_pos (kap_pos _ _ _) hC)
    hB := le_rfl }
  · rw [sum_rv (fun f => qq M M' (b f)) (mu s b M' M), ← hq]; exact mu_sum hs'
  · intro f i
    rcases le_or_gt i (qq M M' (b f)) with hi | hi
    · rw [mu_marg hr f i hi]
      have e : ∑ l ∈ box (fun f => qq M M' (b f)), (if l ((1 : Equiv.Perm F) f) = i then mu s b M' M (rv (fun f => qq M M' (b f)) l) else 0)
          = ∑ l ∈ box (fun f => qq M' M (b f)), (if l f = qq M M' (b f) - i then mu s b M' M l else 0) := by
        rw [hq, ← sum_rv (fun f => qq M M' (b f)) (fun l => if l f = qq M M' (b f) - i then mu s b M' M l else 0)]
        refine sum_congr rfl fun l hl => ?_
        have := mem_box.mp hl f
        refine if_congr ?_ rfl rfl
        simp only [rv, Equiv.Perm.coe_one, id]; omega
      rw [e, mu_marg hs' f _ (by rw [qq_symm (hN f)]; exact Nat.sub_le _ _), hCe]
      have w1 := win_le (hN f) hi
      have w0 := hN f
      rw [show lo M (b f) + (qq M M' (b f) - i) = b f - (lo M' (b f) + i) by unfold lo qq at *; omega,
        Nat.choose_symm (w1.trans (min_le_left _ _)),
        show M' + M - b f = M + M' - b f by omega,
        show M' - (b f - (lo M' (b f) + i)) = (M + M' - b f) - (M - (lo M' (b f) + i)) by unfold lo at *; omega,
        Nat.choose_symm (by unfold lo at *; omega)]
    · rw [sum_eq_zero, sum_eq_zero]
      · intro l hl; exact if_neg (by have := mem_box.mp hl f; simp only [Equiv.Perm.coe_one, id]; omega)
      · intro l hl; exact if_neg (by have := mem_box.mp hl f; omega)
  · intro l _
    have := RR_uu hs' (rv (fun f => qq M M' (b f)) l) (by rw [hq]; exact rv_mem _ _)
    rw [hCe] at this
    exact this
  · intro f i hi
    rw [mu_marg hr f i hi]
    have w1 := win_le (hN f) hi
    have w0 := hN f
    have hx : lo M (b f) + (qq M M' (b f) - i) = b f - (lo M' (b f) + i) := by unfold lo qq at *; omega
    have key := loc_id (hN f) hi
    have p1 : al M (b f) (lo M' (b f) + i) ≠ 0 := (al_pos w1).ne'
    have p2 : al M' (b f) (b f - (lo M' (b f) + i)) ≠ 0 := (al_pos (by unfold lo at *; omega)).ne'
    simp only [uu, Equiv.Perm.coe_one, id, hx, qq_symm (hN f)]
    rw [Nat.choose_symm (w1.trans (min_le_left _ _)), Nat.choose_symm hi]
    push_cast
    have := hC.ne'
    field_simp
    linear_combination ((qq M M' (b f)).choose i : ℝ) * ((b f).choose (lo M' (b f) + i) : ℝ) * key

/-- **The network inequality.** -/
theorem base_bound (r : F → V) (s : F → W) (b : F → ℕ) (M M' : ℕ) (hr : ind r (M+M') b) (hs : ind s (M+M') b)
    (hM : 0 < M) (hM' : 0 < M') :
    ((M+M').choose M : ℝ)^(Fintype.card V + Fintype.card W) ≤
      ∑ x ∈ box b, if ind r M x ∧ ind s M x then
        ∏ f, (((M+M').choose M : ℝ) * ((b f).choose (x f)) / ((M+M'-b f).choose (M - x f))) else 0 := by
  have hN := cap_le hr
  have hs' := ind_comm' hs
  have hq : (fun f => qq M' M (b f)) = fun f => qq M M' (b f) := funext fun f => qq_symm (hN f)
  have hC : (0:ℝ) < ((M+M').choose M : ℝ) := by exact_mod_cast chN M M'
  set q : F → ℕ := fun f => qq M M' (b f) with hqd
  set R := RR r b M M'
  set C : (F → ℕ) → ℝ := fun l => RR s b M' M (rv q l) with hCd
  have sR : Sup q R := RR_sup hr
  have sC : Sup q C := by have := RR_sup hs'; rw [hq] at this; exact this.rev
  have nR : NV q R := RR_nv hr hM
  have nC : NV q C := by have := RR_nv hs' hM'; rw [hq] at this; exact this.rev
  have z0 : 0 < Z q R C 1 (fun _ => (0:ℝ)) := Z_pos sR sC (fun _ => rfl) (fun _ => le_rfl) (fun _ => one_pos)
  let G : Sys (Fintype.card F) M (Fintype.card F) (Z q R C 1 (fun _ => (0:ℝ))) :=
    { F := F, V := V, W := W, q := q, R := R, C := C, r := r, c := s, π := 1, m := 1
      hm := one_pos, hF := by simp
      hQ := fun f => by simp only [q, qq]; omega
      hr := fun v => card_le_univ _
      hc := fun v => card_le_univ _
      hπ := fun _ => rfl
      lR := RR_loc r b M M'
      lC := (RR_loc s b M' M).rev q
      nR := nR, nC := nC, sR := sR, sC := sC, z0 := by simp }
  have D := cal r s b M M' hr hs
  have hB := D.B0
  have main := hard_bound z0 hB G ⟨by simpa [G] using D⟩
  have main' : _ ≤ Z q R C 1 (fun _ => (1:ℝ)) := main
  change _ ^ 1 ≤ _ at main'
  rw [pow_one] at main'
  have hZ : Z q R C 1 (fun _ => (1:ℝ)) = ∑ x ∈ box b, if ind r M x ∧ ind s M x then
      ∏ f, (kap M M' (b f) * ((b f).choose (x f)) / ((M+M'-b f).choose (M - x f))) else 0 := by
    rw [← sum_win hr (fun x => if ind r M x ∧ ind s M x then
      ∏ f, (kap M M' (b f) * ((b f).choose (x f) : ℝ) / ((M+M'-b f).choose (M - x f) : ℝ)) else 0)
      (fun x h => if_neg fun h' => h h'.1)]
    unfold Z
    refine sum_congr rfl fun k hk => ?_
    have ek : ∀ l : F → ℕ, ∏ f, ker ((1 + (1:ℝ)) * algebraMap ℝ ℝ (1/2)) ((1 - (1:ℝ)) * algebraMap ℝ ℝ (1/2)) (q f) (k f) (l ((1 : Equiv.Perm F) f))
        = if k = l then ∏ f, ((q f).choose (k f) : ℝ) else 0 := by
      intro l
      have e1 : (1 + (1:ℝ)) * algebraMap ℝ ℝ (1/2) = 1 := by simp; norm_num
      have e2 : (1 - (1:ℝ)) * algebraMap ℝ ℝ (1/2) = 0 := by simp
      rw [e1, e2]
      simp_rw [ker_one]
      split_ifs with h
      · subst h; simp
      · obtain ⟨f, hf⟩ := Function.ne_iff.mp h
        exact prod_eq_zero (mem_univ f) (if_neg hf)
    simp_rw [ek]
    rw [sum_eq_single k (fun l _ hl => by rw [if_neg (Ne.symm hl), mul_zero]) (fun h => absurd hk h), if_pos rfl]
    have hk' := mem_box.mp hk
    have hx : ∀ f, lo M' (b f) + k f ≤ b f := fun f => (win_le (hN f) (hk' f)).trans (min_le_left _ _)
    have hy : (fun f => lo M (b f) + rv q k f) = fun f => b f - (lo M' (b f) + k f) := by
      funext f; have := hk' f; have := hN f; simp only [rv, q, qq, lo] at *; omega
    simp only [R, C, RR]
    rw [hy]
    simp only [ind_compl hs hx]
    by_cases h1 : ind r M (fun f => lo M' (b f) + k f)
    · by_cases h2 : ind s M (fun f => lo M' (b f) + k f)
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, Algebra.algebraMap_self, RingHom.id_apply, ← prod_mul_distrib, ← prod_mul_distrib]
        refine prod_congr rfl fun f _ => ?_
        have hf := hk' f
        have key := loc_id (hN f) hf
        have hyf := congrFun hy f
        beta_reduce at hyf
        rw [hyf, qq_symm (hN f)]
        have e3 : (qq M M' (b f)).choose (rv q k f) = (qq M M' (b f)).choose (k f) := Nat.choose_symm hf
        rw [e3]
        have p1 : ((qq M M' (b f)).choose (k f) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hf).ne'
        have p2 : ((M+M'-b f).choose (M - (lo M' (b f) + k f)) : ℝ) ≠ 0 := by
          have := win_le (hN f) hf; have := hN f
          exact_mod_cast (Nat.choose_pos (by unfold lo at *; omega)).ne'
        simp only [q]
        field_simp
        linear_combination key
      · simp [h2]
    · simp [h1]
  rw [hZ] at main'
  have hK : 0 < ∏ f, (kap M M' (b f) / ((M+M').choose M : ℝ)) := prod_pos fun f _ => div_pos (kap_pos _ _ _) hC
  refine le_of_mul_le_mul_right ?_ hK
  rw [pow_add]
  refine main'.trans (le_of_eq ?_)
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [← prod_mul_distrib]
    refine prod_congr rfl fun f _ => ?_
    have := hC.ne'
    field_simp
  · simp

end Cal
end LiftStep

end PartP

section PartQ
namespace LiftStep
open Finset

/-! The incidence section below is reused from the OMA proof of the sibling
`mo-198423.R1.H2.R1.H1` by @Qwert-ly, which adapts @edjez's balanced proof. -/

section Incidence
variable {E : Type*} {T : Multiset (Multiset E)} {U : Multiset E}

private theorem mem_total {v : Multiset E} (hTU : T.sum = U) (hv : v ∈ T) {e : E}
    (he : e ∈ v) : e ∈ U := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons]
  exact Multiset.mem_add.mpr (Or.inl he)

private theorem exists_block {e : E} (he : e ∈ T.sum) : ∃ v ∈ T, e ∈ v := by
  induction T using Multiset.induction_on with
  | empty => simp at he
  | cons v T ih =>
    rcases Multiset.mem_add.mp (Multiset.sum_cons v T ▸ he) with hv | ht
    · exact ⟨v, Multiset.mem_cons_self _ _, hv⟩
    · obtain ⟨w, hw, hew⟩ := ih ht
      exact ⟨w, Multiset.mem_cons_of_mem hw, hew⟩

private theorem eq_block_of_mem {v w : Multiset E} {e : E} (hTU : T.sum = U)
    (hU : U.Nodup) (hv : v ∈ T) (hw : w ∈ T) (hev : e ∈ v) (hew : e ∈ w) : v = w := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  rcases Multiset.mem_cons.mp hw with rfl | hw
  · rfl
  · exact (Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hU) hev
      (mem_total rfl hw hew)).elim

private theorem block_nodup {v : Multiset E} (hTU : T.sum = U) (hU : U.Nodup) (hv : v ∈ T) :
    v.Nodup := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  exact (Multiset.nodup_add.mp hU).1

private theorem blocks_nodup (hTU : T.sum = U) (hU : U.Nodup)
    (hNonempty : ∀ v ∈ T, v ≠ 0) : T.Nodup := by
  subst U
  induction T using Multiset.induction_on with
  | empty => exact Multiset.nodup_zero
  | cons v T ih =>
    rw [Multiset.sum_cons] at hU
    obtain ⟨_, hT, hDisjoint⟩ := Multiset.nodup_add.mp hU
    refine Multiset.nodup_cons.mpr ⟨?_, ih (fun w hw =>
      hNonempty w (Multiset.mem_cons_of_mem hw)) hT⟩
    intro hv
    obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero
      (hNonempty v (Multiset.mem_cons_self _ _))
    exact Multiset.disjoint_left.mp hDisjoint he (mem_total rfl hv he)

variable [DecidableEq E]

private theorem members_card (m : Multiset E) (hm : m.Nodup) : Fintype.card ({e // e ∈ m}) = m.card :=
  Fintype.card_of_subtype (p := fun e => e ∈ m) ⟨m, hm⟩ fun _ => Iff.rfl

private theorem members_prod {A : Type*} [CommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∏ i : {e // e ∈ m}, f i.val) = (m.map f).prod := by
  rw [Finset.prod_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

private theorem members_sum {A : Type*} [AddCommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∑ i : {e // e ∈ m}, f i.val) = (m.map f).sum := by
  rw [Finset.sum_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

set_option maxHeartbeats 1000000 in
private theorem partition_map (hTU : T.sum = U) (hU : U.Nodup) :
    ∃ q : {e // e ∈ U} → {v // v ∈ T},
      (∀ e, e.val ∈ (q e).val) ∧
      (∀ v, #{e | q e = v} = v.val.card) ∧
      ∀ (v : {v // v ∈ T}) (z : E → ℕ),
        (∑ i : {e // q e = v}, z i.val.val) = (v.val.map z).sum := by
  have has (e : {e // e ∈ U}) : ∃ v ∈ T, e.val ∈ v :=
    exists_block (show e.val ∈ T.sum from hTU.symm ▸ e.property)
  let q (e : {e // e ∈ U}) : {v // v ∈ T} := ⟨(has e).choose, (has e).choose_spec.1⟩
  have mem (e : {e // e ∈ U}) : e.val ∈ (q e).val := (has e).choose_spec.2
  have loc (e : {e // e ∈ U}) (v : {v // v ∈ T}) : e.val ∈ v.val ↔ q e = v := by
    constructor
    · intro he
      exact Subtype.ext (eq_block_of_mem hTU hU (q e).property v.property (mem e) he)
    · rintro rfl
      exact mem e
  let iso (v : {v // v ∈ T}) : {e // q e = v} ≃ {e // e ∈ v.val} :=
    { toFun := fun i => ⟨i.val.val, (loc i.val v).mpr i.property⟩
      invFun := fun i =>
        let edge : {e // e ∈ U} := ⟨i.val, mem_total hTU v.property i.property⟩
        ⟨edge, (loc edge v).mp i.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  refine ⟨q, mem, ?_, ?_⟩
  · intro v
    rw [← Fintype.card_subtype (fun e => q e = v)]
    exact (Fintype.card_congr (iso v)).trans (members_card _ (block_nodup hTU hU v.property))
  · intro v z
    rw [← members_sum v.val (block_nodup hTU hU v.property) z]
    exact Fintype.sum_equiv (iso v) _ _ (fun _ => rfl)

end Incidence

lemma cover_sum {F V W Ω : Type} [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype Ω] (r : F → V) (s : F → W) (b : F → ℕ) (M : ℕ) (g : Ω → F → ℕ)
    (full : ∀ x : F → ℕ, ind r M x → ind s M x → (∀ e, x e ≤ b e) → ∃ j, ∀ e, g j e = x e)
    (T : (F → ℕ) → ℝ) (hT : ∀ x, 0 ≤ T x) :
    (∑ x ∈ box b, if ind r M x ∧ ind s M x then T x else 0) ≤ ∑ i, T (g i) := by
  classical
  rw [← sum_filter]
  set P := (box b).filter (fun x => ind r M x ∧ ind s M x)
  have h : ∀ x : P, ∃ j, g j = x.1 := fun x => by
    have h' := mem_filter.mp x.2
    obtain ⟨j, hj⟩ := full x.1 h'.2.1 h'.2.2 (mem_box.mp h'.1)
    exact ⟨j, funext hj⟩
  choose j hj using h
  have inj : Function.Injective j := fun x y e => Subtype.ext (by rw [← hj x, ← hj y, e])
  rw [← sum_coe_sort P T]
  calc ∑ x : P, T x.1 = ∑ x : P, T (g (j x)) := sum_congr rfl fun x _ => by rw [hj]
    _ = ∑ i ∈ univ.image j, T (g i) := (sum_image (f := fun i => T (g i)) (g := j) fun x _ y _ e => inj e).symm
    _ ≤ ∑ i, T (g i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hT _

/-- The coverage assumption suffices even with repeated enumerator entries.
The conversion follows `reduce_network` in @Qwert-ly's proof of the sibling. -/
theorem reduce (M N : ℕ) (hM : 3 ≤ M) (hn : 2 * M < N)
    (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ) :
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z M ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup → margin b N →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose M : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose M : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (M - f i e) : ℚ)).prod := by
  classical
  intro margin legal hRS hnd hcap cover
  let Edge := {e // e ∈ R.sum}
  let cap (e : Edge) := b e.val
  let g (i : Ω) (e : Edge) := f i e.val
  obtain ⟨r, _, _, rs⟩ := partition_map (T := R) rfl hnd
  obtain ⟨s, _, _, ss⟩ := partition_map (T := S) hRS.symm hnd
  have hr (v) : (∑ e : {e // r e = v}, cap e.val) = N :=
    (rs v b).trans (hcap _ (Multiset.mem_add.mpr (Or.inl v.property)))
  have hs (v) : (∑ e : {e // s e = v}, cap e.val) = N :=
    (ss v b).trans (hcap _ (Multiset.mem_add.mpr (Or.inr v.property)))
  have full (x : Edge → ℕ) (hx : ∀ v, (∑ e : {e // r e = v}, x e.val) = M)
      (hy : ∀ v, (∑ e : {e // s e = v}, x e.val) = M)
      (hz : ∀ e, x e ≤ cap e) : ∃ j, ∀ e, g j e = x e := by
    let z (e : E) := if h : e ∈ R.sum then x ⟨e,h⟩ else 0
    have val (e : Edge) : z e.val = x e := by simp [z, e.property]
    have ok : legal z := by
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases Multiset.mem_add.mp ht with hr' | hs'
        · refine (rs ⟨t,hr'⟩ z).symm.trans (Eq.trans ?_ (hx ⟨t,hr'⟩))
          exact Finset.sum_congr rfl fun i _ => val i.val
        · refine (ss ⟨t,hs'⟩ z).symm.trans (Eq.trans ?_ (hy ⟨t,hs'⟩))
          exact Finset.sum_congr rfl fun i _ => val i.val
      · intro e he
        exact (val ⟨e,he⟩).trans_le (hz ⟨e,he⟩)
    obtain ⟨j,hj⟩ := cover z ok
    exact ⟨j, fun e => (hj e.val e.property).trans (val e)⟩
  have nonempty (t : Multiset E) (ht : t ∈ R + S) : t ≠ 0 := by
    intro h
    have hh := hcap t ht
    change (t.map b).sum = N at hh
    simp only [h, Multiset.map_zero, Multiset.sum_zero] at hh
    omega
  have cardR : Fintype.card {v // v ∈ R} = R.card :=
    members_card R (blocks_nodup rfl hnd fun v hv =>
      nonempty v (Multiset.mem_add.mpr (Or.inl hv)))
  have cardS : Fintype.card {v // v ∈ S} = S.card :=
    members_card S (blocks_nodup hRS.symm hnd fun v hv =>
      nonempty v (Multiset.mem_add.mpr (Or.inr hv)))
  obtain ⟨M', rfl⟩ : ∃ M', N = M + M' := ⟨N - M, by omega⟩
  have h := (base_bound r s cap M M' (fun v => hr v) (fun v => hs v) (by omega) (by omega)).trans
    (cover_sum r s cap M g (fun x h1 h2 h3 => full x h1 h2 h3)
      (fun x => ∏ e, (((M+M').choose M : ℝ) * ((cap e).choose (x e)) / ((M+M'-cap e).choose (M - x e))))
      (fun x => by positivity))
  rw [cardR, cardS] at h
  have h' : ((M+M').choose M : ℚ) ^ (R.card + S.card) ≤ ∑ i, ∏ e : Edge,
      (((M+M').choose M : ℚ) * ((cap e).choose (g i e)) / ((M+M'-cap e).choose (M - g i e))) := by
    have c : ((((M+M').choose M : ℚ) ^ (R.card + S.card) : ℚ) : ℝ) ≤ ((∑ i, ∏ e : Edge,
      (((M+M').choose M : ℚ) * ((cap e).choose (g i e)) / ((M+M'-cap e).choose (M - g i e))) : ℚ) : ℝ) := by
      push_cast; exact h
    exact Rat.cast_le.mp c
  refine h'.trans_eq (sum_congr rfl ?_)
  intro i _
  exact members_prod R.sum hnd (fun e => ((M+M').choose M : ℚ) *
    ((b e).choose (f i e) : ℚ) / ((M+M' - b e).choose (M - f i e) : ℚ))

end LiftStep

end PartQ

private theorem mo_198423_R1_H2_R1_H2 : OMA.R_mo_198423_R1_H2_R1.H2 := by
  intro M N hM hn E Ω _ R S b f margin legal hRS hnd _ hcap _ _ cover
  exact LiftStep.reduce M N hM hn E Ω R S b f hRS hnd hcap cover

theorem OMA.solution : type_of% @OMA.S_mo_198423.main := OMA.R_mo_198423_R1.main mo_198423_R1_H1 (OMA.R_mo_198423_R1_H2_R1.main mo_198423_R1_H2_R1_H1 mo_198423_R1_H2_R1_H2)
