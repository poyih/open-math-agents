import OMAReductions.R_Erdos74_erdos_74_variants_sqrt_R2
import Mathlib

-- Step Erdos74.erdos_74.variants.sqrt.R2.H1: hypothesis H1 of reduction Erdos74.erdos_74.variants.sqrt.R2.
-- H1 is the bridge from per-subgraph `Nat.sqrt n` edge-deletion bounds to the real bound
-- `maxSubgraphEdgeDistToBipartite n ≤ √n`. Direct proof from the definitions: every member of
-- `subgraphEdgeDistsToBipartite G n` is `minEdgeDistToBipartite A ≤ E.ncard ≤ Nat.sqrt n` for the
-- witness `E` of the per-subgraph hypothesis, so the `sSup` is `≤ Nat.sqrt n` (empty case: `sSup ∅ = 0`),
-- and `Nat.sqrt n ≤ √n` (`Real.nat_sqrt_le_real_sqrt`).
-- Not a vendored root: the reduction's other obligation H2 is refuted by the proved disproof
-- `OMA.disproof` of Erdos74.erdos_74.variants.sqrt; H1 itself is a true general bridge and is proved here.

namespace H1Proof

open Erdos74

theorem H1_proof : OMA.R_Erdos74_erdos_74_variants_sqrt_R2.H1 := by
  unfold OMA.R_Erdos74_erdos_74_variants_sqrt_R2.H1
  intro V G hdel n
  unfold Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
  by_cases hne : (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n).Nonempty
  · have hnat : sSup (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) ≤ Nat.sqrt n := by
      refine csSup_le hne ?_
      rintro m ⟨A, hcard, hfin, rfl⟩
      obtain ⟨E, hEsub, hEcard, hEbip⟩ := hdel n A hcard hfin
      have hmem : E.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A :=
        ⟨E, hEsub, hEbip, rfl⟩
      exact le_trans (Nat.sInf_le hmem) hEcard
    have hreal : ((sSup (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) : ℕ) : ℝ) ≤
        ((Nat.sqrt n : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    exact le_trans hreal Real.nat_sqrt_le_real_sqrt
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    simp [Real.sqrt_nonneg]

end H1Proof

theorem OMA.solution : OMA.R_Erdos74_erdos_74_variants_sqrt_R2.H1 :=
  H1Proof.H1_proof
