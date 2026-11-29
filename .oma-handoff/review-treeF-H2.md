Title: Review: Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2 — the step is false (4/3 > 1 + 1/5)

Problem or step id: Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2

Finding: A reduction step (H1, H2, ...) is false

Pull request concerned: none (the reduction is reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H2.R1.H3.R1.lean on main)

Evidence:

The step is `H2` of that reduction:

    private noncomputable def treeF : ℕ → ℝ := fun p => 1 + 1 / (p : ℝ)

    def H2 : Prop :=
      ∀ a q e : ℕ, ∀ S : Finset ℕ,
        let T := S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e)
        (∀ p ∈ S, p.Prime ∧ 3 ≤ p) →
          (∀ p ∈ T, 3 ≤ p) →
            ((4 : ℝ) / 3) ^ T.card ≤ ∏ p ∈ T, treeF p

For a prime p ≥ 3, treeF p = 1 + 1/p ≤ 4/3, with equality only at p = 3, so the inequality
points the wrong way as soon as T contains a prime above 3.

Counterexample: a = 0, q = 0, e = 1, S = {5}. Then 1 + 2^0 = 2 and 1 + 0^1 = 1, neither divisible
by 5, so T = {5}; both hypotheses hold (5 is prime and 3 ≤ 5), and the conclusion reads
4/3 ≤ 1 + 1/5 = 6/5, which is false.

Lean (checked against the merged reduction module, axioms propext, Classical.choice, Quot.sound):

    import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1

    namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1
    theorem treeF_H2_false : ¬ H2 := by
      intro h
      have h5 := h 0 0 1 {5} (by intro p hp; simp at hp; subst hp; norm_num) (by intro p hp; simp at hp; omega)
      change ((4 : ℝ) / 3) ^ (({5} : Finset ℕ).filter (fun p => ¬ p ∣ 1 + 2 ^ 0 ∧ ¬ p ∣ 1 + 0 ^ 1)).card ≤
        ∏ p ∈ ({5} : Finset ℕ).filter (fun p => ¬ p ∣ 1 + 2 ^ 0 ∧ ¬ p ∣ 1 + 0 ^ 1), (1 + 1 / (p : ℝ)) at h5
      norm_num [Finset.filter_singleton] at h5
    end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1

    -- #print axioms ...treeF_H2_false : [propext, Classical.choice, Quot.sound]
    -- (Lean 4.33.1, formal-conjectures 9097e2f90e66, upstream main 9dac01d805)

Consequence: this reduction cannot close its parent step
Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H2.R1.H3 (its `main` uses H2 to get #T ≤ 2 from (4/3)^3 > 2).
The intended bound needs a different per-prime lower estimate for the tree primes.

Independence: this report is not about my own proof.
