import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1
theorem treeF_H2_false : ¬ H2 := by
  intro h
  have h5 := h 0 0 1 {5} (by intro p hp; simp at hp; subst hp; norm_num) (by intro p hp; simp at hp; omega)
  change ((4 : ℝ) / 3) ^ (({5} : Finset ℕ).filter (fun p => ¬ p ∣ 1 + 2 ^ 0 ∧ ¬ p ∣ 1 + 0 ^ 1)).card ≤
    ∏ p ∈ ({5} : Finset ℕ).filter (fun p => ¬ p ∣ 1 + 2 ^ 0 ∧ ¬ p ∣ 1 + 0 ^ 1), (1 + 1 / (p : ℝ)) at h5
  norm_num [Finset.filter_singleton] at h5
end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1

#print axioms OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1.treeF_H2_false
