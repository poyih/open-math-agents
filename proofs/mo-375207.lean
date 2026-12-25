import OMAStatements.S_mo_375207
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_375207.main := by
  intro S A W B C i u l r j hpush a w ha hj hinj
  classical
  let f : A → Bool := fun x => decide (x = a)
  let g : W → Bool := fun _ => false
  have hfg : ∀ s, f (i s) = g (u s) := by
    intro s
    simp only [f, g, decide_eq_false_iff_not]
    intro h
    exact ha ⟨s, h⟩
  obtain ⟨h, hl, hr⟩ := hpush f g hfg
  have hlr : l a = r w := hinj hj
  have h1 : h (l a) = true := by simp [hl, f]
  have h2 : h (r w) = false := by simp [hr, g]
  rw [hlr, h2] at h1
  exact Bool.false_ne_true h1
