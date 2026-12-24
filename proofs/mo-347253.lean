import OMAStatements.S_mo_347253
import Mathlib.Algebra.BigOperators.Pi

namespace OMA.S_mo_347253

private lemma cell_eq_zero_of_not_mem {O R : Type} [DecidableEq O] [AddCommGroup R]
    {S : Set O} {i : O} (hi : i ∉ S) (r : R) : cell S i r = 0 := by
  funext j
  simp only [cell, Pi.zero_apply, ite_eq_right_iff]
  intro h
  exact absurd (h ▸ j.property) hi

private lemma cell_mem_range_of_path {T O C R : Type} [DecidableEq O] [AddCommGroup C]
    [AddCommGroup R] {π : T → O} {S : Set O} {edge : T → T → Prop} {d : C →+ (S → R)}
    (hedge : ∀ x y, edge x y → π x ≠ π y → π x ∈ S → ∀ r : R,
      ∃ (c : C) (s : R), d c = cell S (π x) r + cell S (π y) s)
    {x y : T} (hpath : Relation.ReflTransGen edge x y) (hy : π y ∉ S) :
    ∀ r : R, cell S (π x) r ∈ Set.range d := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro r
    exact ⟨0, by rw [map_zero, cell_eq_zero_of_not_mem hy]⟩
  | @head a b hab _ ih =>
    intro r
    by_cases haS : π a ∈ S
    · by_cases heq : π a = π b
      · rw [heq]
        exact ih r
      · obtain ⟨c, s, hc⟩ := hedge a b hab heq haS r
        obtain ⟨c', hc'⟩ := ih s
        refine ⟨c - c', ?_⟩
        rw [map_sub, hc, hc', add_sub_cancel_right]
    · exact ⟨0, by rw [map_zero, cell_eq_zero_of_not_mem haS]⟩

end OMA.S_mo_347253

open OMA.S_mo_347253 in
theorem OMA.solution : type_of% @OMA.S_mo_347253.main := by
  intro T O C R _ _ _ π S _ edge d hπ hreach hedge f
  have hcell : ∀ i : S, ∃ c : C, d c = cell S i.val (f i) := by
    intro i
    obtain ⟨x, hx⟩ := hπ i.val
    obtain ⟨y, hy, hpath⟩ := hreach x
    have hmem := cell_mem_range_of_path hedge hpath hy (f i)
    rwa [hx] at hmem
  choose c hc using hcell
  refine ⟨∑ i : S, c i, ?_⟩
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply, hc, cell]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : j.val ≠ i.val := fun h => hij (Subtype.ext h.symm)
    simp [hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj
