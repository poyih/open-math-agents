import OMAStatements.S_mo_421025
import Mathlib.GroupTheory.PGroup

namespace OMA.P_mo_421025

open Finset

private lemma card_outcomes_modeq {p r d : ℕ} (hp : p.Prime) (a : Fin d → ℕ) (t : ℕ) :
    OMA.S_mo_421025.outcomes a (p ^ r) t ≡ OMA.S_mo_421025.constantOutcomes a (p ^ r) t [MOD p] := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < p ^ r := pow_pos hp.pos r
  have : NeZero (p ^ r) := ⟨hpos.ne'⟩
  let S := {f : Fin (p ^ r) → Fin d // t = ∑ i, a (f i)}
  let eFin : Fin (p ^ r) ≃ ZMod (p ^ r) := (ZMod.finEquiv (p ^ r)).toEquiv
  let shift (k : ZMod (p ^ r)) (f : Fin (p ^ r) → Fin d) : Fin (p ^ r) → Fin d :=
    fun i => f (eFin.symm (eFin i + k))
  have hsum : ∀ (k : ZMod (p ^ r)) (f : Fin (p ^ r) → Fin d),
      ∑ i : Fin (p ^ r), a (shift k f i) = ∑ i : Fin (p ^ r), a (f i) := by
    intro k f
    let σ : Fin (p ^ r) ≃ Fin (p ^ r) :=
      eFin.trans ((Equiv.addRight k).trans eFin.symm)
    exact Equiv.sum_comp σ (fun i => a (f i))
  let _ : MulAction (Multiplicative (ZMod (p ^ r))) S := {
    smul := fun k f => ⟨shift (Multiplicative.toAdd k) f.val, by
      rw [hsum]; exact f.property⟩
    one_smul := fun f => by
      apply Subtype.ext
      funext i
      change f.val (eFin.symm (eFin i + 0)) = f.val i
      simp
    mul_smul := fun k₁ k₂ f => by
      apply Subtype.ext
      funext i
      change f.val (eFin.symm (eFin i + (Multiplicative.toAdd k₁ + Multiplicative.toAdd k₂))) =
        f.val (eFin.symm (eFin (eFin.symm (eFin i + Multiplicative.toAdd k₁)) + Multiplicative.toAdd k₂))
      simp [add_assoc]
  }
  have hpg : IsPGroup p (Multiplicative (ZMod (p ^ r))) :=
    IsPGroup.of_card (n := r) (by simp [Nat.card_eq_fintype_card, ZMod.card])
  have hmod : Fintype.card S ≡
      Fintype.card (MulAction.fixedPoints (Multiplicative (ZMod (p ^ r))) S) [MOD p] :=
    by simpa only [Nat.card_eq_fintype_card] using IsPGroup.card_modEq_card_fixedPoints hpg S
  have hcardS : Fintype.card S = OMA.S_mo_421025.outcomes a (p ^ r) t := by
    unfold OMA.S_mo_421025.outcomes
    rw [Fintype.card_subtype]
  have hcardFix : Fintype.card (MulAction.fixedPoints (Multiplicative (ZMod (p ^ r))) S) =
      OMA.S_mo_421025.constantOutcomes a (p ^ r) t := by
    unfold OMA.S_mo_421025.constantOutcomes
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    refine {
      toFun := fun x => ⟨x.val.val ⟨0, hpos⟩, by
        have hconst : ∀ i : Fin (p ^ r), x.val.val i = x.val.val ⟨0, hpos⟩ := by
          intro i
          have hfix := x.property (Multiplicative.ofAdd (eFin i - eFin ⟨0, hpos⟩))
          have hval := congrArg (fun s : S => s.val ⟨0, hpos⟩) hfix
          change x.val.val (eFin.symm (eFin ⟨0, hpos⟩ + (eFin i - eFin ⟨0, hpos⟩))) =
            x.val.val ⟨0, hpos⟩ at hval
          simpa using hval
        have hprop := x.val.property
        simp_rw [hconst] at hprop
        simpa [Finset.sum_const, Finset.card_fin] using hprop⟩
      invFun := fun j => ⟨⟨fun _ => j.val, by
        simpa [Finset.sum_const, Finset.card_fin] using j.property⟩, by
        intro k
        apply Subtype.ext
        funext i
        rfl⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        funext i
        have hfix := x.property (Multiplicative.ofAdd (eFin i - eFin ⟨0, hpos⟩))
        have hval := congrArg (fun s : S => s.val ⟨0, hpos⟩) hfix
        change x.val.val (eFin.symm (eFin ⟨0, hpos⟩ + (eFin i - eFin ⟨0, hpos⟩))) =
          x.val.val ⟨0, hpos⟩ at hval
        simpa using hval.symm
      right_inv := fun j => by
        apply Subtype.ext
        rfl
    }
  rw [← hcardS, ← hcardFix]
  exact hmod

end OMA.P_mo_421025

theorem OMA.solution : type_of% @OMA.S_mo_421025.main := by
  intro p hp r d a t
  exact OMA.P_mo_421025.card_outcomes_modeq hp a t
