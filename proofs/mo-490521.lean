import OMAStatements.S_mo_490521
import Mathlib

open OMA.S_mo_490521

private lemma tate_mem_subgroup {l : ℕ} {P : Type} [AddCommGroup P] (P0 : AddSubgroup P)
    [AddGroup.FG (P ⧸ P0)] {x : ℕ → P} (hx : x ∈ Tate l P) (n : ℕ) : x n ∈ P0 := by
  have : Module.Finite ℤ (P ⧸ P0) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : IsNoetherian ℤ (P ⧸ P0) := inferInstance
  let K : ℕ →o Submodule ℤ (P ⧸ P0) :=
    { toFun := fun m =>
        { carrier := {q | (l ^ m) • q = 0}
          add_mem' := fun {a b} ha hb => by
            change (l ^ m) • (a + b) = 0
            rw [smul_add, ha, hb, add_zero]
          zero_mem' := by simp
          smul_mem' := fun c {a} ha => by
            change (l ^ m) • (c • a) = 0
            rw [smul_comm, ha, smul_zero] }
      monotone' := fun m1 m2 hm q hq => by
        change (l ^ m2) • q = 0
        change (l ^ m1) • q = 0 at hq
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [pow_add, mul_comm, mul_smul, hq, smul_zero] }
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance K
  have hpow : ∀ m a, (l ^ m) • x (a + m) = x a := by
    intro m
    induction m with
    | zero => intro a; simp
    | succ m ih =>
      intro a
      rw [pow_succ, mul_smul, ← add_assoc, hx.2 (a + m), ih a]
  let q : ℕ → P ⧸ P0 := fun m => QuotientAddGroup.mk' P0 (x m)
  have hqpow : ∀ m a, (l ^ m) • q (a + m) = q a := by
    intro m a
    dsimp only [q]
    rw [← map_nsmul, hpow m a]
  have hq0 : q 0 = 0 := by
    dsimp only [q]
    rw [hx.1, map_zero]
  have hmem : q (n + k) ∈ K (n + k) := by
    change (l ^ (n + k)) • q (n + k) = 0
    have := hqpow (n + k) 0
    rw [zero_add, hq0] at this
    exact this
  have hmemk : q (n + k) ∈ K k := by
    rw [hk (n + k) (Nat.le_add_left k n)]
    exact hmem
  have hqn : q n = 0 := by
    rw [← hqpow k n]
    exact hmemk
  exact (QuotientAddGroup.eq_zero_iff (x n)).mp hqn

theorem OMA.solution : type_of% @OMA.S_mo_490521.main := by
  intro l PA PX _ _ PA0 PX0 _ _ α hbij
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, fun n => ?_⟩
    · dsimp only
      rw [hx.1, map_zero]
    · dsimp only
      rw [← map_nsmul, hx.2 n]
  · intro x hx y hy hxy
    funext n
    have hxn : x n ∈ PA0 := tate_mem_subgroup PA0 hx n
    have hyn : y n ∈ PA0 := tate_mem_subgroup PA0 hy n
    exact hbij.injOn hxn hyn (congr_fun hxy n)
  · intro y hy
    have hy0 : ∀ n, y n ∈ PX0 := fun n => tate_mem_subgroup PX0 hy n
    have hex : ∀ n, ∃ a ∈ PA0, α a = y n := fun n => hbij.surjOn (hy0 n)
    choose x hxmem hxα using hex
    refine ⟨x, ⟨?_, ?_⟩, funext hxα⟩
    · exact hbij.injOn (hxmem 0) PA0.zero_mem (by rw [hxα 0, hy.1, map_zero])
    · intro n
      refine hbij.injOn (PA0.nsmul_mem (hxmem (n + 1)) l) (hxmem n) ?_
      rw [map_nsmul, hxα (n + 1), hy.2 n, hxα n]
