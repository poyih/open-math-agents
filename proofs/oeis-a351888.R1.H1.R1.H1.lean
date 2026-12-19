import OMAReductions.R_oeis_a351888_R1_H1_R1

-- Credit: @para1lel


section
/-
The general matrix-tree theorem below is adapted for this Mathlib revision from
https://github.com/karlesmarin/formalizations/tree/b22d35c505ef75fcf17920dd47b30eebb4fee450
Copyright 2026 Carles Marín. Released under the Apache License, Version 2.0.

This file extracts the general theorem and its spanning-tree count corollary from
the merged Open Math Agents proof of MO 100816. The import and corollary names
have been changed so the theorem can be used independently.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      'License' shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      'Licensor' shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      'Legal Entity' shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      'control' means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      'You' (or 'Your') shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      'Source' form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      'Object' form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      'Work' shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      'Derivative Works' shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      'Contribution' shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, 'submitted'
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as 'Not a Contribution.'

      'Contributor' shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a 'NOTICE' text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an 'AS IS' BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets '[]'
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same 'printed page' as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the 'License');
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an 'AS IS' BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

section
open Equiv Finset

namespace Matrix

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]


theorem det_mul_eq_sum_det_submatrix_mul_prod (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ g : m → n, (A.submatrix id g).det * ∏ i, B (g i) i := by
  conv_lhs => rw [det_apply']
  simp_rw [mul_apply, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id_eq, Finset.prod_mul_distrib]
  ring

omit [Fintype n] in

private theorem fiberSum (A : Matrix m n R) (B : Matrix n m R)
    (φ : Fin (Fintype.card m) → n) :
    ∑ π : Equiv.Perm (Fin (Fintype.card m)),
        (A.submatrix id fun j => φ (π (Fintype.equivFin m j))).det
          * ∏ i, B (φ (π (Fintype.equivFin m i))) i
      = (A.submatrix (Fintype.equivFin m).symm φ).det
          * (B.submatrix φ (Fintype.equivFin m).symm).det := by
  set e := Fintype.equivFin m
  have hA : ∀ π : Equiv.Perm (Fin (Fintype.card m)),
      (A.submatrix id fun j => φ (π (e j))).det
        = ((Equiv.Perm.sign π : ℤ) : R) * (A.submatrix e.symm φ).det := by
    intro π
    have e1 : (A.submatrix id fun j => φ (π (e j)))
        = ((A.submatrix e.symm φ).submatrix id ⇑π).submatrix ⇑e ⇑e := by
      ext i j; simp [submatrix_apply]
    rw [e1, Matrix.det_submatrix_equiv_self e, det_permute']
  have hB : ∀ π : Equiv.Perm (Fin (Fintype.card m)),
      (∏ i, B (φ (π (e i))) i) = ∏ a, B (φ (π a)) (e.symm a) :=
    fun π => Fintype.prod_equiv e _ _ fun i => by simp
  simp_rw [hA, hB]
  rw [det_apply' (B.submatrix φ e.symm), Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [submatrix_apply]
  ring

section Regroup

variable [LinearOrder n]

omit [DecidableEq m] [Fintype n] in
private theorem card_image_univ {g : m → n} (hg : Function.Injective g) :
    (Finset.image g Finset.univ).card = Fintype.card m := by
  rw [Finset.card_image_of_injective _ hg, Finset.card_univ]


private noncomputable def cbPerm {g : m → n} (hg : Function.Injective g) :
    Equiv.Perm (Fin (Fintype.card m)) :=
  Equiv.ofBijective
    (fun a => ((Finset.image g Finset.univ).orderIsoOfFin (card_image_univ hg)).symm
      ⟨g ((Fintype.equivFin m).symm a), Finset.mem_image_of_mem g (Finset.mem_univ _)⟩)
    (Function.Injective.bijective_of_finite (by
      intro a b hab
      have h3 := ((Finset.image g Finset.univ).orderIsoOfFin
        (card_image_univ hg)).symm.injective hab
      exact (Fintype.equivFin m).symm.injective (hg (Subtype.ext_iff.mp h3))))

omit [DecidableEq m] [Fintype n] in
private theorem cbPerm_spec {g : m → n} (hg : Function.Injective g) (j : m) :
    (Finset.image g Finset.univ).orderEmbOfFin (card_image_univ hg)
      (cbPerm hg (Fintype.equivFin m j)) = g j := by
  rw [← Finset.coe_orderIsoOfFin_apply]
  simp only [cbPerm, Equiv.ofBijective_apply, Equiv.symm_apply_apply,
    OrderIso.apply_symm_apply]

omit [DecidableEq m] [Fintype n] in
private theorem image_comp_orderEmbOfFin (S : Finset n) (hS : S.card = Fintype.card m)
    (π : Equiv.Perm (Fin (Fintype.card m))) :
    Finset.image (fun j => S.orderEmbOfFin hS (π (Fintype.equivFin m j))) Finset.univ = S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact S.orderEmbOfFin_mem hS _
  · intro hx
    have hx' : x ∈ Finset.image (S.orderEmbOfFin hS) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]; exact hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx'
    obtain ⟨a, ha⟩ := hx'
    exact ⟨(Fintype.equivFin m).symm (π.symm a), by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ha⟩


theorem det_mul_cauchyBinet (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det =
      ∑ S : {s : Finset n // s.card = Fintype.card m},
        (A.submatrix (Fintype.equivFin m).symm (S.1.orderEmbOfFin S.2)).det *
        (B.submatrix (S.1.orderEmbOfFin S.2) (Fintype.equivFin m).symm).det := by
  classical
  rw [det_mul_eq_sum_det_submatrix_mul_prod]
  simp_rw [← fiberSum A B]
  rw [Finset.sum_sigma']
  have hvanish : ∀ g : m → n, ¬ Function.Injective g →
      (A.submatrix id g).det * ∏ i, B (g i) i = 0 := by
    intro g hg
    rw [Function.not_injective_iff] at hg
    obtain ⟨a, b, hgab, hab⟩ := hg
    rw [det_zero_of_column_eq hab fun x => by simp [submatrix_apply, hgab], zero_mul]
  rw [← Finset.sum_subset (Finset.filter_subset (fun g => Function.Injective g) Finset.univ)
    (fun g _ hgf => hvanish g fun hinj => hgf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩))]
  symm
  refine Finset.sum_bij
    (fun p _ => fun j => p.1.1.orderEmbOfFin p.1.2 (p.2 (Fintype.equivFin m j)))
    ?hi ?inj ?surj ?h
  case hi =>
    intro p _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun a b hab => ?_⟩
    exact (Fintype.equivFin m).injective
      (p.2.injective ((p.1.1.orderEmbOfFin p.1.2).injective hab))
  case inj =>
    rintro ⟨⟨S1, hS1⟩, π1⟩ _ ⟨⟨S2, hS2⟩, π2⟩ _ heq
    dsimp only at heq
    have hSeq : S1 = S2 := by
      rw [← image_comp_orderEmbOfFin S1 hS1 π1, ← image_comp_orderEmbOfFin S2 hS2 π2, heq]
    subst hSeq
    have hπ : π1 = π2 := by
      refine Equiv.ext fun a => ?_
      have h3 := congrFun heq ((Fintype.equivFin m).symm a)
      simp only [Equiv.apply_symm_apply] at h3
      exact (S1.orderEmbOfFin hS1).injective h3
    rw [hπ]
  case surj =>
    intro g hg
    rw [Finset.mem_filter] at hg
    refine ⟨⟨⟨Finset.image g Finset.univ, card_image_univ hg.2⟩, cbPerm hg.2⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    funext j
    exact cbPerm_spec hg.2 j
  case h =>
    intro p _
    rfl

end Regroup

end Matrix
end

section
open Finset Matrix Sym2

namespace SimpleGraph

variable (R : Type*) {α : Type*} (G : SimpleGraph α)


def orientedIncMatrix [Zero R] [One R] [Neg R] [LinearOrder α] [DecidableRel G.Adj] :
    Matrix α (Sym2 α) R :=
  .of fun v e => if e ∈ G.incidenceSet v then (if v = e.sup then 1 else -1) else 0

variable {R}

section Ring

variable [Ring R] [LinearOrder α] [DecidableRel G.Adj] {u v w : α} {e : Sym2 α}

theorem orientedIncMatrix_apply :
    G.orientedIncMatrix R v e
      = if e ∈ G.incidenceSet v then (if v = e.sup then 1 else -1) else 0 := rfl

theorem orientedIncMatrix_of_notMem_incidenceSet (h : e ∉ G.incidenceSet v) :
    G.orientedIncMatrix R v e = 0 := by
  rw [orientedIncMatrix_apply, if_neg h]


theorem orientedIncMatrix_mul_self :
    G.orientedIncMatrix R v e * G.orientedIncMatrix R v e = G.incMatrix R v e := by
  rw [orientedIncMatrix_apply, incMatrix_apply']
  by_cases h : e ∈ G.incidenceSet v
  · rw [if_pos h, if_pos h]
    by_cases hs : v = e.sup <;> simp [hs]
  · simp [h]


theorem orientedIncMatrix_apply_mul_apply_of_adj (hadj : G.Adj u w) :
    G.orientedIncMatrix R u s(u, w) * G.orientedIncMatrix R w s(u, w) = -1 := by
  have hne : u ≠ w := hadj.ne
  have hu : s(u, w) ∈ G.incidenceSet u := G.mk'_mem_incidenceSet_left_iff.2 hadj
  have hw : s(u, w) ∈ G.incidenceSet w := G.mk'_mem_incidenceSet_right_iff.2 hadj
  rw [orientedIncMatrix_apply, orientedIncMatrix_apply, if_pos hu, if_pos hw, sup_mk]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs : u ⊔ w = w := sup_eq_right.2 hlt.le
    rw [if_neg (fun h => hlt.ne (h.trans hs)), if_pos hs.symm]
    simp
  · have hs : u ⊔ w = u := sup_eq_left.2 hgt.le
    rw [if_pos hs.symm, if_neg (fun h => hgt.ne (h.trans hs))]
    simp


theorem orientedIncMatrix_apply_add_apply_of_adj (hadj : G.Adj u w) :
    G.orientedIncMatrix R u s(u, w) + G.orientedIncMatrix R w s(u, w) = 0 := by
  have hne : u ≠ w := hadj.ne
  have hu : s(u, w) ∈ G.incidenceSet u := G.mk'_mem_incidenceSet_left_iff.2 hadj
  have hw : s(u, w) ∈ G.incidenceSet w := G.mk'_mem_incidenceSet_right_iff.2 hadj
  rw [orientedIncMatrix_apply, orientedIncMatrix_apply, if_pos hu, if_pos hw, sup_mk]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs : u ⊔ w = w := sup_eq_right.2 hlt.le
    rw [if_neg (fun h => hlt.ne (h.trans hs)), if_pos hs.symm]
    simp
  · have hs : u ⊔ w = u := sup_eq_left.2 hgt.le
    rw [if_pos hs.symm, if_neg (fun h => hgt.ne (h.trans hs))]
    simp


theorem orientedIncMatrix_apply_mul_apply_of_ne (hne : u ≠ w) (he : e ≠ s(u, w)) :
    G.orientedIncMatrix R u e * G.orientedIncMatrix R w e = 0 := by
  by_cases hu : e ∈ G.incidenceSet u
  · by_cases hw : e ∈ G.incidenceSet w
    · exact absurd (G.incidenceSet_inter_incidenceSet_subset hne ⟨hu, hw⟩) he
    · rw [G.orientedIncMatrix_of_notMem_incidenceSet hw, mul_zero]
  · rw [G.orientedIncMatrix_of_notMem_incidenceSet hu, zero_mul]

end Ring

section Lap

variable [Ring R] [Fintype α] [LinearOrder α] [DecidableRel G.Adj]


theorem orientedIncMatrix_mul_transpose :
    G.orientedIncMatrix R * (G.orientedIncMatrix R)ᵀ = G.lapMatrix R := by
  ext u w
  rw [mul_apply]
  simp_rw [transpose_apply]
  by_cases huw : u = w
  · subst huw
    simp_rw [G.orientedIncMatrix_mul_self]
    rw [sum_incMatrix_apply, lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_eq,
      adjMatrix_apply, if_neg (G.irrefl), sub_zero]
  · rw [lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_ne _ huw, adjMatrix_apply, zero_sub]
    by_cases hadj : G.Adj u w
    · rw [if_pos hadj, Finset.sum_eq_single s(u, w)
        (fun e _ he => G.orientedIncMatrix_apply_mul_apply_of_ne huw he)
        (fun he => absurd (mem_univ _) he)]
      exact G.orientedIncMatrix_apply_mul_apply_of_adj hadj
    · rw [if_neg hadj, neg_zero]
      refine Finset.sum_eq_zero fun e _ => ?_
      rcases eq_or_ne e s(u, w) with rfl | he
      · rw [G.orientedIncMatrix_of_notMem_incidenceSet
          (fun hmem => hadj (G.mk'_mem_incidenceSet_left_iff.1 hmem)), zero_mul]
      · exact G.orientedIncMatrix_apply_mul_apply_of_ne huw he

end Lap

end SimpleGraph
end

section
open Finset Matrix Sym2

namespace SimpleGraph


scoped instance sym2LinearOrder {V : Type*} [LinearOrder V] : LinearOrder (Sym2 V) :=
  LinearOrder.lift' (fun e => toLex (e.inf, e.sup)) fun e₁ e₂ h =>
    Sym2.inf_eq_inf_and_sup_eq_sup.1 (by
      have := toLex.injective h
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩)

variable (R : Type*) {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)


def reducedIncMatrix [Zero R] [One R] [Neg R] : Matrix {v // v ≠ v₀} (Sym2 V) R :=
  (G.orientedIncMatrix R).submatrix Subtype.val id


def reducedLapMatrix [AddGroupWithOne R] : Matrix {v // v ≠ v₀} {v // v ≠ v₀} R :=
  (G.lapMatrix R).submatrix Subtype.val Subtype.val

variable {R}


theorem reducedLapMatrix_eq_mul_transpose [Ring R] :
    G.reducedLapMatrix R v₀ = G.reducedIncMatrix R v₀ * (G.reducedIncMatrix R v₀)ᵀ := by
  rw [reducedLapMatrix, ← orientedIncMatrix_mul_transpose,
    submatrix_mul _ _ _ id _ Function.bijective_id, reducedIncMatrix, transpose_submatrix]


theorem det_reducedLapMatrix_eq_sum_sq [CommRing R] :
    (G.reducedLapMatrix R v₀).det
      = ∑ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v // v ≠ v₀}},
          ((G.reducedIncMatrix R v₀).submatrix
            (Fintype.equivFin {v // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2)).det ^ 2 := by
  rw [reducedLapMatrix_eq_mul_transpose, Matrix.det_mul_cauchyBinet]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [sq]
  congr 1
  rw [← Matrix.det_transpose, transpose_submatrix, Matrix.transpose_transpose]

end SimpleGraph
end

section
open Finset Matrix Sym2

namespace SimpleGraph

variable {V : Type*} {H : SimpleGraph V} {v₀ : V}


theorem Connected.exists_adj_dist_succ (hconn : H.Connected) {u : V} (hu : u ≠ v₀) :
    ∃ w, H.Adj u w ∧ H.dist w v₀ + 1 = H.dist u v₀ := by
  obtain ⟨p, hp⟩ := (hconn u v₀).exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hu
  | @cons _ w _ h q =>
    refine ⟨w, h, le_antisymm ?_ ?_⟩
    · -- dist w v₀ + 1 ≤ dist u v₀ : the tail of a geodesic bounds dist w v₀
      have hq : H.dist w v₀ ≤ q.length := dist_le q
      have : q.length + 1 = H.dist u v₀ := by simpa using hp
      omega
    · -- dist u v₀ ≤ dist w v₀ + 1 : prepend the edge to a geodesic from w
      obtain ⟨r, hr⟩ := (hconn w v₀).exists_walk_length_eq_dist
      have := dist_le (Walk.cons h r)
      simpa [hr] using this

variable (hconn : H.Connected) (v₀)


noncomputable def treeParent (u : {v : V // v ≠ v₀}) : V :=
  (hconn.exists_adj_dist_succ u.2).choose

theorem treeParent_adj (u : {v : V // v ≠ v₀}) : H.Adj ↑u (treeParent v₀ hconn u) :=
  (hconn.exists_adj_dist_succ u.2).choose_spec.1

theorem treeParent_dist (u : {v : V // v ≠ v₀}) :
    H.dist (treeParent v₀ hconn u) v₀ + 1 = H.dist ↑u v₀ :=
  (hconn.exists_adj_dist_succ u.2).choose_spec.2


noncomputable def parentEdge (u : {v : V // v ≠ v₀}) : Sym2 V :=
  s(↑u, treeParent v₀ hconn u)

theorem parentEdge_mem_edgeSet (u : {v : V // v ≠ v₀}) :
    parentEdge v₀ hconn u ∈ H.edgeSet := (treeParent_adj v₀ hconn u)


theorem parentEdge_injective : Function.Injective (parentEdge v₀ hconn) := by
  intro u u' h
  rw [parentEdge, parentEdge, Sym2.eq_iff] at h
  rcases h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
  · exact Subtype.ext h₁
  · -- u = parent u' and parent u = u' force dist u = dist u + 2
    have d₁ := treeParent_dist v₀ hconn u
    have d₂ := treeParent_dist v₀ hconn u'
    rw [← h₁] at d₂
    rw [h₂] at d₁
    omega


theorem eq_or_dist_lt_of_mem_parentEdge {x : V} {w : {v : V // v ≠ v₀}}
    (hx : x ∈ parentEdge v₀ hconn w) :
    x = ↑w ∨ H.dist x v₀ < H.dist ↑w v₀ := by
  rw [parentEdge, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · right
    have := treeParent_dist v₀ hconn w
    omega



section PartB

variable {R : Type*} {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] {v₀ : V}

variable (R G v₀)


theorem det_minor_eq_zero_of_not_subset_edgeSet [CommRing R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀})
    (hx : ¬ ↑S ⊆ G.edgeSet) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det = 0 := by
  obtain ⟨x, hxS, hxE⟩ := Set.not_subset.1 hx
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, S.orderEmbOfFin hS j₀ = x := by
    have hx' : x ∈ Set.range (S.orderEmbOfFin hS) := (S.range_orderEmbOfFin hS).symm ▸ hxS
    exact hx'
  refine det_eq_zero_of_column_eq_zero j₀ fun i => ?_
  rw [submatrix_apply, hj₀, reducedIncMatrix, submatrix_apply]
  exact G.orientedIncMatrix_of_notMem_incidenceSet fun hmem =>
    hxE (G.incidenceSet_subset _ hmem)


theorem det_minor_eq_zero_of_not_connected [CommRing R] [IsDomain R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀})
    (hsub : ↑S ⊆ G.edgeSet) (hdis : ¬ (fromEdgeSet (↑S : Set (Sym2 V))).Connected) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det = 0 := by
  classical
  set H : SimpleGraph V := fromEdgeSet (↑S : Set (Sym2 V)) with hH
  -- a vertex unreachable from the root
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, ¬ H.Reachable v₀ u₀ := by
    by_contra hall
    push Not at hall
    have : Nonempty V := ⟨v₀⟩
    exact hdis ⟨fun u v => (hall u).symm.trans (hall v)⟩
  have hu₀v₀ : u₀ ≠ v₀ := by rintro rfl; exact hu₀ (Reachable.refl u₀)
  -- the component indicator, on all of V
  set wt : V → R := fun v => if H.Reachable v u₀ then 1 else 0 with hwt
  have hwt_v₀ : wt v₀ = 0 := if_neg fun h => hu₀ h
  -- the full-vertex-sum of any S-edge column against wt vanishes
  have hcol : ∀ x ∈ S, ∑ v, wt v * G.orientedIncMatrix R v x = 0 := by
    intro x hxS
    induction x with | _ a b =>
    have hGadj : G.Adj a b := G.mem_edgeSet.1 (hsub hxS)
    have hHadj : H.Adj a b := by
      rw [hH, fromEdgeSet_adj]; exact ⟨hxS, hGadj.ne⟩
    have hsupp : ∀ v ∈ (Finset.univ : Finset V), v ∉ ({a, b} : Finset V) →
        wt v * G.orientedIncMatrix R v s(a, b) = 0 := by
      intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [G.orientedIncMatrix_of_notMem_incidenceSet, mul_zero]
      intro hmem
      rcases (Sym2.mem_iff).1 hmem.2 with rfl | rfl
      · exact hv.1 rfl
      · exact hv.2 rfl
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V)) hsupp,
      Finset.sum_pair hGadj.ne]
    have hreach : wt a = wt b := by
      simp only [hwt]
      by_cases h : H.Reachable a u₀
      · rw [if_pos h, if_pos (hHadj.symm.reachable.trans h)]
      · rw [if_neg h, if_neg fun h' => h (hHadj.reachable.trans h')]
    rw [hreach, ← mul_add, orientedIncMatrix_apply_add_apply_of_adj _ hGadj, mul_zero]
  -- transport to a vecMul kernel vector of the minor
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  set e := Fintype.equivFin {v : V // v ≠ v₀} with he
  refine ⟨fun i => wt ↑(e.symm i), ?_, ?_⟩
  · intro hzero
    have h1 : wt ↑(e.symm (e ⟨u₀, hu₀v₀⟩)) = (0 : R) := congrFun hzero (e ⟨u₀, hu₀v₀⟩)
    rw [Equiv.symm_apply_apply] at h1
    have : wt u₀ = 1 := if_pos (Reachable.refl u₀)
    rw [this] at h1
    exact one_ne_zero h1
  · funext j
    have hxS : S.orderEmbOfFin hS j ∈ S := S.orderEmbOfFin_mem hS j
    have hsum := hcol _ hxS
    rw [Matrix.vecMul, Pi.zero_apply]
    simp only [dotProduct, submatrix_apply, reducedIncMatrix]
    -- sum over the subtype = sum over V minus the (vanishing) root term
    calc ∑ i, wt ↑(e.symm i)
          * G.orientedIncMatrix R ↑(e.symm i) (S.orderEmbOfFin hS j)
        = ∑ u : {v : V // v ≠ v₀}, wt ↑u
          * G.orientedIncMatrix R ↑u (S.orderEmbOfFin hS j) :=
          Fintype.sum_equiv e.symm _ _ fun i => rfl
      _ = ∑ v ∈ Finset.univ.erase v₀, wt v
          * G.orientedIncMatrix R v (S.orderEmbOfFin hS j) := by
          exact (Finset.sum_subtype (Finset.univ.erase v₀)
            (fun x => by simp [Finset.mem_erase])
            (fun v => wt v * G.orientedIncMatrix R v (S.orderEmbOfFin hS j))).symm
      _ = 0 := by
          have h2 : (∑ v ∈ Finset.univ.erase v₀,
                wt v * G.orientedIncMatrix R v (S.orderEmbOfFin hS j))
              + wt v₀ * G.orientedIncMatrix R v₀ (S.orderEmbOfFin hS j)
              = ∑ v, wt v * G.orientedIncMatrix R v (S.orderEmbOfFin hS j) :=
            Finset.sum_erase_add Finset.univ _ (Finset.mem_univ v₀)
          rw [hwt_v₀, zero_mul, add_zero] at h2
          rw [h2]
          exact hsum

end PartB



section PartC

variable {R : Type*} {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] {v₀ : V}

variable (R G v₀)


theorem sq_det_minor_eq_one_of_connected [CommRing R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀})
    (hsub : ↑S ⊆ G.edgeSet) (hconn : (fromEdgeSet (↑S : Set (Sym2 V))).Connected) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det ^ 2 = 1 := by
  classical
  set k := Fintype.card {v : V // v ≠ v₀} with hk
  set e := Fintype.equivFin {v : V // v ≠ v₀} with he
  set M := (G.reducedIncMatrix R v₀).submatrix e.symm (S.orderEmbOfFin hS) with hM
  -- parent edges live in S
  have hpe_mem : ∀ u : {v : V // v ≠ v₀}, parentEdge v₀ hconn u ∈ S := by
    intro u
    have h1 : (fromEdgeSet (↑S : Set (Sym2 V))).Adj ↑u (treeParent v₀ hconn u) :=
      treeParent_adj v₀ hconn u
    rw [fromEdgeSet_adj] at h1
    rw [parentEdge]
    exact Finset.mem_coe.1 h1.1
  -- parent edges are G-edges, incident to their vertex
  have hpe_inc : ∀ u : {v : V // v ≠ v₀}, parentEdge v₀ hconn u ∈ G.incidenceSet ↑u := by
    intro u
    exact ⟨hsub (hpe_mem u), by rw [parentEdge]; exact Sym2.mem_mk_left _ _⟩
  -- the sorting key
  set key : {v : V // v ≠ v₀} → ℕ ×ₗ V :=
    fun u => toLex ((fromEdgeSet (↑S : Set (Sym2 V))).dist ↑u v₀, ↑u) with hkey
  have hkey_inj : Function.Injective key := by
    intro u u' h
    have h2 := congrArg (Prod.snd ∘ ofLex) h
    exact Subtype.ext h2
  -- entry analysis: a nonzero entry against a parent edge forces equality or a key drop
  have hentry : ∀ u w : {v : V // v ≠ v₀},
      G.orientedIncMatrix R ↑u (parentEdge v₀ hconn w) ≠ 0 → u = w ∨ key u < key w := by
    intro u w hne
    have hmem : ↑u ∈ parentEdge v₀ hconn w := by
      by_contra hmem
      exact hne (G.orientedIncMatrix_of_notMem_incidenceSet fun hinc => hmem hinc.2)
    rcases eq_or_dist_lt_of_mem_parentEdge v₀ hconn hmem with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Prod.Lex.toLex_lt_toLex.2 (Or.inl h))
  -- squared diagonal entries are 1
  have hdiag : ∀ u : {v : V // v ≠ v₀},
      G.orientedIncMatrix R ↑u (parentEdge v₀ hconn u) ^ 2 = 1 := by
    intro u
    rw [sq, G.orientedIncMatrix_mul_self, G.incMatrix_of_mem_incidenceSet (hpe_inc u)]
  -- the parent-edge bijection onto S, as an equiv to Fin k
  have hbij : Function.Bijective
      (fun u : {v : V // v ≠ v₀} => (⟨parentEdge v₀ hconn u, hpe_mem u⟩ : {x // x ∈ S})) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u u' h => parentEdge_injective v₀ hconn (Subtype.ext_iff.1 h), ?_⟩
    rw [Fintype.card_coe, hS]
  set ce : {v : V // v ≠ v₀} ≃ Fin k :=
    (Equiv.ofBijective _ hbij).trans (S.orderIsoOfFin hS).toEquiv.symm with hce
  have hce_apply : ∀ u, S.orderEmbOfFin hS (ce u) = parentEdge v₀ hconn u := by
    intro u
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [hce]
  -- the recolumned matrix is M reindexed by (e, ce)
  set T : Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} R :=
    Matrix.of fun u w => G.orientedIncMatrix R ↑u (parentEdge v₀ hconn w) with hT
  have hTM : T = M.submatrix e ce := by
    ext u w
    rw [hT, hM]
    simp only [Matrix.of_apply, submatrix_apply, Equiv.symm_apply_apply,
      reducedIncMatrix, hce_apply]
    rfl
  -- det T = ± det M, so the squares agree
  have hdet_sq : T.det ^ 2 = M.det ^ 2 := by
    have hsplit : T = (M.submatrix e e).submatrix id ⇑(ce.trans e.symm) := by
      rw [hTM]; ext u w
      simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [hsplit, det_permute', Matrix.det_submatrix_equiv_self, mul_pow]
    have hsgn : ((Equiv.Perm.sign (ce.trans e.symm) : ℤ) : R) ^ 2 = 1 := by
      rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
    rw [hsgn, one_mul]
  -- sort the index by the key: an equiv Fin k ≃ {v ≠ v₀} along which the key is strictly mono
  have hkeycard : (Finset.univ.image key).card = k := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  have hbij2 : Function.Bijective
      (fun u : {v : V // v ≠ v₀} =>
        (⟨key u, Finset.mem_image_of_mem key (Finset.mem_univ u)⟩ :
          {x // x ∈ Finset.univ.image key})) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u u' h => hkey_inj (Subtype.ext_iff.1 h), ?_⟩
    rw [Fintype.card_coe, hkeycard]
  set σ : Fin k ≃ {v : V // v ≠ v₀} :=
    ((Finset.univ.image key).orderIsoOfFin hkeycard).toEquiv.trans
      (Equiv.ofBijective _ hbij2).symm with hσ
  have hσ_key : ∀ i, key (σ i) = (Finset.univ.image key).orderEmbOfFin hkeycard i := by
    intro i
    rw [← Finset.coe_orderIsoOfFin_apply]
    have h3 : (⟨key (σ i), Finset.mem_image_of_mem key (Finset.mem_univ _)⟩ :
        {x // x ∈ Finset.univ.image key})
        = (Finset.univ.image key).orderIsoOfFin hkeycard i := by
      rw [hσ]
      exact (Equiv.ofBijective _ hbij2).apply_symm_apply _
    exact Subtype.ext_iff.1 h3
  have hσ_mono : StrictMono fun i => key (σ i) := by
    intro i j hij
    show key (σ i) < key (σ j)
    rw [hσ_key, hσ_key]
    exact ((Finset.univ.image key).orderEmbOfFin hkeycard).strictMono hij
  -- triangularity of the sorted matrix
  have htri : (T.submatrix σ σ).BlockTriangular id := by
    intro i j hji
    by_contra hne
    rcases hentry (σ i) (σ j) hne with h | h
    · exact absurd (σ.injective h) (fun h' => absurd (h' ▸ hji) (lt_irrefl _))
    · exact absurd (hσ_mono.lt_iff_lt.1 h) (not_lt.2 hji.le)
  -- assemble
  have hdet' : (T.submatrix σ σ).det = T.det := Matrix.det_submatrix_equiv_self σ T
  rw [← hdet_sq, ← hdet', Matrix.det_of_isUpperTriangular htri, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [submatrix_apply]
  exact hdiag (σ i)

end PartC



section Dichotomy

variable (R : Type*) {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)

open scoped Classical in

theorem sq_det_minor_eq_ite [CommRing R] [IsDomain R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀}) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det ^ 2
      = if ↑S ⊆ G.edgeSet ∧ (fromEdgeSet (↑S : Set (Sym2 V))).Connected then 1 else 0 := by
  classical
  by_cases hsub : (↑S : Set (Sym2 V)) ⊆ G.edgeSet
  · by_cases hconn : (fromEdgeSet (↑S : Set (Sym2 V))).Connected
    · rw [if_pos ⟨hsub, hconn⟩]
      exact sq_det_minor_eq_one_of_connected R G v₀ S hS hsub hconn
    · rw [if_neg fun h => hconn h.2,
        det_minor_eq_zero_of_not_connected R G v₀ S hS hsub hconn]
      ring
  · rw [if_neg fun h => hsub h.1,
      det_minor_eq_zero_of_not_subset_edgeSet R G v₀ S hS hsub]
    ring

end Dichotomy

end SimpleGraph
end

section
open Finset Matrix Sym2

namespace SimpleGraph

variable (R : Type*) {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)


theorem card_ne_root_add_one : Fintype.card {v : V // v ≠ v₀} + 1 = Fintype.card V := by
  classical
  have h1 : Fintype.card {v : V // v ≠ v₀}
      = Fintype.card V - Fintype.card {v : V // v = v₀} :=
    Fintype.card_subtype_compl _
  rw [Fintype.card_subtype_eq] at h1
  have h2 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v₀⟩
  omega

omit [DecidableRel G.Adj] in

theorem connected_fromEdgeSet_iff_isTree (S : Finset (Sym2 V))
    (hS : S.card = Fintype.card {v : V // v ≠ v₀}) (hsub : ↑S ⊆ G.edgeSet) :
    (fromEdgeSet (↑S : Set (Sym2 V))).Connected ↔ (fromEdgeSet (↑S : Set (Sym2 V))).IsTree := by
  constructor
  · intro hconn
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hno_diag : (↑S : Set (Sym2 V)) \ Sym2.diagSet = ↑S :=
      sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e heS hediag =>
        G.not_isDiag_of_mem_edgeSet (hsub heS) hediag)
    have hcard_edge : Nat.card (fromEdgeSet (↑S : Set (Sym2 V))).edgeSet = S.card := by
      rw [edgeSet_fromEdgeSet, hno_diag, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hcard_edge, hS, Nat.card_eq_fintype_card]
    exact card_ne_root_add_one v₀
  · exact fun h => h.connected

open scoped Classical in

theorem det_reducedLapMatrix_eq_card_spanningTrees [CommRing R] [IsDomain R] :
    (G.reducedLapMatrix R v₀).det
      = ((Finset.univ.filter
          (fun S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}} =>
            ↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).IsTree)).card : R) := by
  rw [det_reducedLapMatrix_eq_sum_sq]
  calc ∑ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}},
        ((G.reducedIncMatrix R v₀).submatrix
          (Fintype.equivFin {v : V // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2)).det ^ 2
      = ∑ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}},
          if ↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).IsTree
            then (1 : R) else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [sq_det_minor_eq_ite R G v₀ S.1 S.2]
        refine if_congr (and_congr_right fun hsub => ?_) rfl rfl
        exact connected_fromEdgeSet_iff_isTree G v₀ S.1 S.2 hsub
    _ = _ := by
        rw [Finset.sum_boole]

end SimpleGraph
end

open SimpleGraph Matrix Finset

private abbrev Trees {V:Type*} (G:SimpleGraph V) := {H:SimpleGraph V // H≤G ∧ H.IsTree}
private theorem edgeCard {V:Type*} [Fintype V] [DecidableEq V] (v:V) (H:SimpleGraph V) (ht:H.IsTree)
    [Fintype H.edgeSet] : H.edgeFinset.card=Fintype.card {u:V // u≠v} := by
  have hh := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←H.edgeFinset_card] at hh
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  omega

theorem SimpleGraph.det_reducedLapMatrix_eq_natCard_spanningTrees {V:Type*} [Fintype V] [LinearOrder V] (G:SimpleGraph V)
    [DecidableRel G.Adj] (v:V) : (G.reducedLapMatrix ℤ v).det=(Nat.card {H : SimpleGraph V // H ≤ G ∧ H.IsTree} : ℤ) := by
  classical
  rw [G.det_reducedLapMatrix_eq_card_spanningTrees]
  congr 1
  let k := Fintype.card {u:V // u≠v}
  let good := Finset.univ.filter (fun S:{s:Finset (Sym2 V)//s.card=k} =>
    (S.1:Set (Sym2 V))⊆G.edgeSet ∧ (fromEdgeSet (S.1:Set (Sym2 V))).IsTree)
  change good.card=Nat.card (Trees G)
  have ok (S:good) : (S.val.val:Set (Sym2 V))⊆G.edgeSet ∧ (fromEdgeSet (S.val.val:Set (Sym2 V))).IsTree :=
    (Finset.mem_filter.mp S.property).2
  have ed (S:good) : (fromEdgeSet (S.val.val:Set (Sym2 V))).edgeSet=S.val.val := by
    rw [edgeSet_fromEdgeSet]; exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun x hx hd => G.not_isDiag_of_mem_edgeSet ((ok S).1 hx) hd)
  let e : good ≃ Trees G := {
    toFun := fun S => ⟨fromEdgeSet (S.val.val:Set (Sym2 V)),edgeSet_subset_edgeSet.mp (by rw [ed]; exact (ok S).1),(ok S).2⟩
    invFun := fun H => ⟨⟨H.val.edgeFinset,edgeCard v H.val H.property.2⟩,by
      apply Finset.mem_filter.mpr; exact ⟨Finset.mem_univ _,by simpa using edgeSet_mono H.property.1,by simpa using H.property.2⟩⟩
    left_inv := fun S => by apply Subtype.ext; apply Subtype.ext; apply Finset.coe_injective; simp [ed]
    right_inv := fun H => by apply Subtype.ext; simp }
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
end

section
namespace TriangleTreeMinor
open Matrix OMA.S_oeis_a351888

abbrev Nonroot (n : ℕ) := {v : V n // v.1.val ≠ 0}

def height {n : ℕ} (v : V n) := 2 * v.1.val + if v.2.val = 0 then 1 else v.2.val - 1

def parent {n : ℕ} (v : Nonroot n) : V n :=
  if v.val.2.val = 0 then ⟨v.val.1, ⟨1, by have := v.property; omega⟩⟩
  else if v.val.2.val = 1 then
    ⟨⟨v.val.1.val - 1, by have := v.val.1.isLt; omega⟩, ⟨0, by omega⟩⟩
  else ⟨v.val.1, ⟨v.val.2.val - 1, by have := v.val.2.isLt; omega⟩⟩

theorem height_parent {n : ℕ} (v : Nonroot n) : height (parent v) < height v.val := by
  have := v.property
  unfold parent
  split <;> rename_i h
  · simp [height, h]
  · split <;> rename_i h'
    · simp [height, h']; omega
    · have he : v.val.2.val - 1 ≠ 0 := by omega
      simp only [height, if_neg h, if_neg he]; omega

theorem adjacent_parent {n : ℕ} (v : Nonroot n) : (G n).Adj v.val (parent v) := by
  refine ⟨fun e => (height_parent v).ne (congrArg height e.symm), ?_⟩
  have := v.property
  by_cases h : v.val.2.val = 0
  · rw [parent, if_pos h]
    exact Or.inl (Or.inl ⟨rfl, by simp [h]⟩)
  · rw [parent, if_neg h]
    split <;> rename_i h'
    · exact Or.inr (Or.inr ⟨by dsimp; omega, by simp [h'], by simp [h']⟩)
    · exact Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)

/-- Column v is the signed edge from its parent to v, with the root row removed. -/
def treeMinor (n : ℕ) : Matrix (Nonroot n) (Nonroot n) ℤ := fun u v =>
  if u = v then 1 else if u.val = parent v then -1 else 0

theorem treeMinor_det (n : ℕ) : (treeMinor n).det = 1 := by
  classical
  let h : Nonroot n → ℕ := fun x => height x.val
  have lower {i j : Nonroot n} (hne : i ≠ j) (hle : h j ≤ h i) : treeMinor n i j = 0 := by
    have hx : i.val ≠ parent j := by
      intro e
      have hh := height_parent j
      rw [← e] at hh
      exact (not_lt_of_ge hle) hh
    simp [treeMinor, hne, hx]
  have htri : (treeMinor n).BlockTriangular h := by
    intro i j hlt
    exact lower (fun e => (ne_of_gt hlt) (congrArg h e)) hlt.le
  rw [htri.det]
  refine Finset.prod_eq_one fun k _ => ?_
  have he : (treeMinor n).toSquareBlock h k = 1 := by
    ext i j
    change treeMinor n i.val j.val = _
    by_cases hij : i = j
    · subst j; simp [treeMinor]
    · have hv : i.val ≠ j.val := fun e => hij (Subtype.ext e)
      rw [lower hv (le_of_eq (j.property.trans i.property.symm)), Matrix.one_apply_ne hij]
  rw [he, Matrix.det_one]

end TriangleTreeMinor
end

section
namespace TriangleCotree
open Matrix OMA.S_oeis_a351888

abbrev Site (n : ℕ) := {z : Fin n × Fin n // 0 < z.1.val ∧ 0 < z.2.val ∧ z.1.val + z.2.val < n}

def upperCell {n : ℕ} (s : Site n) : V n :=
  ⟨⟨n - s.val.2.val - 1, by have := s.val.2.isLt; omega⟩,
   ⟨2 * s.val.1.val, by have := s.property.2.2; dsimp; omega⟩⟩

def lowerCell {n : ℕ} (s : Site n) : V n :=
  ⟨⟨n - s.val.2.val, by have := s.property.2.1; omega⟩,
   ⟨2 * s.val.1.val + 1, by have := s.property.2.2; dsimp; omega⟩⟩

theorem link_rel {n : ℕ} (s : Site n) : R n (upperCell s) (lowerCell s) := by
  right
  have := s.property.2.2
  refine ⟨?_, ?_, rfl⟩
  · change n - s.val.2.val - 1 + 1 = n - s.val.2.val
    omega
  · change (2 * s.val.1.val + 1) % 2 = 1
    omega

theorem link_adj {n : ℕ} (s : Site n) : (G n).Adj (upperCell s) (lowerCell s) := by
  refine ⟨fun h => ?_, Or.inl (link_rel s)⟩
  have hh := congrArg (fun v : V n => v.2.val) h
  dsimp [upperCell, lowerCell] at hh
  omega

theorem vertex_ext {n : ℕ} {v w : V n} (hr : v.1.val = w.1.val) (hc : v.2.val = w.2.val) : v = w :=
  Sigma.ext (Fin.ext hr) ((Fin.heq_ext_iff (congrArg (fun i => 2 * i + 1) hr)).2 hc)

/-- Every upward link except the first in its row is indexed by exactly one interior face. -/
theorem unique_link {n : ℕ} {v w : V n} (hr : v.1.val + 1 = w.1.val)
    (ho : w.2.val % 2 = 1) (hc : v.2.val + 1 = w.2.val) (hfirst : 1 < w.2.val) :
    ∃! s : Site n, upperCell s = v ∧ lowerCell s = w := by
  have hv := v.2.isLt
  have hw := w.1.isLt
  let s : Site n := ⟨(⟨v.2.val / 2, by omega⟩, ⟨n - w.1.val, by omega⟩), by dsimp; omega⟩
  refine ⟨s, ⟨vertex_ext (by dsimp [upperCell, s]; omega) (by dsimp [upperCell, s]; omega),
    vertex_ext (by dsimp [lowerCell, s]; omega) (by dsimp [lowerCell, s]; omega)⟩, ?_⟩
  rintro u ⟨_, hl⟩
  have h₁ := congrArg (fun a : V n => a.1.val) hl
  have h₂ := congrArg (fun a : V n => a.2.val) hl
  have hu := u.val.2.isLt
  dsimp [lowerCell] at h₁ h₂
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> dsimp [s] <;> omega

/-- The face boundary minor evaluates signed incidence at the mesh side (x,y) → (x+1,y). -/
def minor (n : ℕ) : Matrix (Site n) (Site n) ℤ := fun e s =>
  (if e = s then 1 else 0) -
    (if e.val.1.val + 1 = s.val.1.val ∧ e.val.2 = s.val.2 then 1 else 0)

theorem minor_det (n : ℕ) : (minor n).det = 1 := by
  classical
  let x : Site n → ℕ := fun s => s.val.1.val
  have lower {i j : Site n} (hne : i ≠ j) (hle : x j ≤ x i) : minor n i j = 0 := by
    have hx : i.val.1.val + 1 ≠ j.val.1.val := by change j.val.1.val ≤ i.val.1.val at hle; omega
    simp [minor, hne, hx]
  have htri : (minor n).BlockTriangular x := fun _ _ hlt =>
    lower (fun e => (ne_of_gt hlt) (congrArg x e)) hlt.le
  rw [htri.det]
  refine Finset.prod_eq_one fun k _ => ?_
  have he : (minor n).toSquareBlock x k = 1 := by
    ext i j
    change minor n i.val j.val = _
    by_cases hij : i = j
    · subst j; simp [minor]
    · rw [lower (fun e => hij (Subtype.ext e)) (le_of_eq (j.property.trans i.property.symm)),
        Matrix.one_apply_ne hij]
  rw [he, Matrix.det_one]

end TriangleCotree
end

section
open Matrix
namespace TriangleCycleGram

/-- A reduced incidence matrix and a face-boundary matrix give equal Gram determinants
when their complementary tree minors are unimodular. -/
theorem complementary_gram {t c : Type*} [Fintype t] [Fintype c] [DecidableEq t] [DecidableEq c]
    (T : Matrix t t ℤ) (C : Matrix t c ℤ) (A : Matrix t c ℤ) (F : Matrix c c ℤ)
    (hT : IsUnit T.det) (hF : IsUnit F.det) (hboundary : T * A + C * F = 0) :
    let D := fromCols T C
    let Z := fromRows A F
    (D * Dᵀ).det = (Zᵀ * Z).det := by
  let X := T⁻¹ * C
  have hC : T * X = C := by simp [X, ← Matrix.mul_assoc, T.mul_nonsing_inv hT]
  have hA : A = -(X * F) := by
    have he := congrArg (T⁻¹ * ·) (eq_neg_of_add_eq_zero_left hboundary)
    simpa [X, ← Matrix.mul_assoc, T.nonsing_inv_mul hT] using he
  have hD : fromCols T C = T * fromCols 1 X := by rw [mul_fromCols, Matrix.mul_one, hC]
  have hZ : fromRows A F = fromRows (-X) 1 * F := by rw [fromRows_mul, Matrix.one_mul, Matrix.neg_mul, hA]
  have hunit (k : ℤ) (hk : IsUnit k) : k * k = 1 := by
    rcases Int.isUnit_iff.mp hk with h | h <;> norm_num [h]
  dsimp only
  rw [hD, hZ, transpose_mul, transpose_mul]
  let P := fromCols (1 : Matrix t t ℤ) X
  let Q := fromRows (-X) (1 : Matrix c c ℤ)
  have hleft : (T * P) * (Pᵀ * Tᵀ) = T * (P * Pᵀ) * Tᵀ := by simp [Matrix.mul_assoc]
  have hright : (Fᵀ * Qᵀ) * (Q * F) = Fᵀ * (Qᵀ * Q) * F := by simp [Matrix.mul_assoc]
  rw [hleft, hright]
  dsimp only [P, Q]
  simp only [det_mul, det_transpose, transpose_fromCols, transpose_fromRows,
    transpose_one, transpose_neg, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg]
  rw [mul_right_comm, hunit _ hT, one_mul, mul_right_comm, hunit _ hF, one_mul,
    det_one_add_mul_comm, add_comm]

end TriangleCycleGram
end

section
namespace OMA.TriangleFaceIncidence

open scoped BigOperators

abbrev Site (n : ℕ) :=
  {z : Fin n × Fin n // 0 < z.1.val ∧ 0 < z.2.val ∧ z.1.val + z.2.val < n}

abbrev Point := ℤ × ℤ

def sitePoint {n : ℕ} (z : Site n) : Point := (z.val.1.val, z.val.2.val)

theorem sitePoint_injective (n : ℕ) : Function.Injective (@sitePoint n) := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · have h' := congrArg Prod.fst h
    dsimp [sitePoint] at h'
    exact_mod_cast h'
  · have h' := congrArg Prod.snd h
    dsimp [sitePoint] at h'
    exact_mod_cast h'

inductive Direction
  | horizontal | vertical | diagonal
  deriving DecidableEq

open Direction

instance : Fintype Direction where
  elems := {horizontal, vertical, diagonal}
  complete d := by cases d <;> simp

/-- An oriented mesh side is specified by its source and direction. -/
abbrev Side := Point × Direction

def offset : Direction → Point
  | horizontal => (1, 0)
  | vertical => (0, 1)
  | diagonal => (1, -1)

def advance (p : Point) (d : Direction) : Point :=
  (p.1 + (offset d).1, p.2 + (offset d).2)

def retreat (p : Point) (d : Direction) : Point :=
  (p.1 - (offset d).1, p.2 - (offset d).2)

@[simp] theorem advance_retreat (p : Point) (d : Direction) :
    advance (retreat p d) d = p := by cases p; simp [advance, retreat]

@[simp] theorem retreat_advance (p : Point) (d : Direction) :
    retreat (advance p d) d = p := by cases p; simp [advance, retreat]

/-- Lower-left lattice coordinate of a downward cell. -/
abbrev Down (n : ℕ) := {z : Fin n × Fin n // z.1.val + z.2.val + 1 < n}

abbrev Crossing (n : ℕ) := Down n × Direction

def downPoint {n : ℕ} (z : Down n) : Point := (z.val.1.val, z.val.2.val)

private theorem downPoint_injective (n : ℕ) : Function.Injective (@downPoint n) := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · have h' := congrArg Prod.fst h
    dsimp [downPoint] at h'
    exact_mod_cast h'
  · have h' := congrArg Prod.snd h
    dsimp [downPoint] at h'
    exact_mod_cast h'

/-- The horizontal and diagonal sides start above the base coordinate of the
    downward cell, and the vertical side starts to its right. -/
def source (p : Point) : Direction → Point
  | horizontal | diagonal => (p.1, p.2 + 1)
  | vertical => (p.1 + 1, p.2)

def sourceBase (p : Point) : Direction → Point
  | horizontal | diagonal => (p.1, p.2 - 1)
  | vertical => (p.1 - 1, p.2)

@[simp] theorem source_sourceBase (p : Point) (d : Direction) :
    source (sourceBase p d) d = p := by cases p; cases d <;> simp [source, sourceBase]

@[simp] theorem sourceBase_source (p : Point) (d : Direction) :
    sourceBase (source p d) d = p := by cases p; cases d <;> simp [source, sourceBase]

/-- The actual mesh side crossed by this primal edge. -/
def crossedSide {n : ℕ} (c : Crossing n) : Side := (source (downPoint c.1) c.2, c.2)

theorem crossedSide_injective (n : ℕ) : Function.Injective (@crossedSide n) := by
  rintro ⟨a, d⟩ ⟨b, e⟩ h
  have he : d = e := congrArg Prod.snd h
  subst e
  have hs : source (downPoint a) d = source (downPoint b) d := congrArg Prod.fst h
  have hab := downPoint_injective n <| by simpa using congrArg (fun p => sourceBase p d) hs
  subst b
  rfl

def InClosedTriangle (n : ℕ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ n

theorem crossedSide_closed {n : ℕ} (c : Crossing n) :
    InClosedTriangle n (crossedSide c).1 ∧
      InClosedTriangle n (advance (crossedSide c).1 c.2) := by
  obtain ⟨a, d⟩ := c
  have h := a.property
  cases d <;> simp [InClosedTriangle, crossedSide, downPoint, source, advance, offset] <;> omega

private theorem downPoint_exists {n : ℕ} (p : Point) (hx : 0 ≤ p.1) (hy : 0 ≤ p.2)
    (hs : p.1 + p.2 + 1 < n) : ∃ z : Down n, downPoint z = p := by
  let x : Fin n := ⟨p.1.toNat, by omega⟩
  let y : Fin n := ⟨p.2.toNat, by omega⟩
  refine ⟨⟨(x, y), ?_⟩, Prod.ext ?_ ?_⟩
  · dsimp [x, y]; omega
  · dsimp [downPoint, x]; omega
  · dsimp [downPoint, y]; omega

private theorem incidentSource_exists {n : ℕ} (p : Site n) (d : Direction) :
    ∃ z : Down n, source (downPoint z) d = sitePoint p := by
  have ⟨hx, hy, hs⟩ := p.property
  obtain ⟨z, hz⟩ := downPoint_exists (n := n) (sourceBase (sitePoint p) d)
    (by cases d <;> (simp [sourceBase, sitePoint] <;> omega))
    (by cases d <;> simp [sourceBase, sitePoint] <;> omega)
    (by cases d <;> simp [sourceBase, sitePoint] <;> omega)
  exact ⟨z, by rw [hz, source_sourceBase]⟩

private theorem incidentTarget_exists {n : ℕ} (p : Site n) (d : Direction) :
    ∃ z : Down n, source (downPoint z) d = retreat (sitePoint p) d := by
  have ⟨hx, hy, hs⟩ := p.property
  obtain ⟨z, hz⟩ := downPoint_exists (n := n) (sourceBase (retreat (sitePoint p) d) d)
    (by cases d <;> simp [sourceBase, retreat, offset, sitePoint] <;> omega)
    (by cases d <;> simp [sourceBase, retreat, offset, sitePoint] <;> omega)
    (by cases d <;> simp [sourceBase, retreat, offset, sitePoint] <;> omega)
  exact ⟨z, by rw [hz, source_sourceBase]⟩

/-- Every ambient mesh side incident to a strict interior site crosses a primal edge. -/
theorem crossedSide_exists_of_incident {n : ℕ} (p : Site n) (s : Side)
    (h : s.1 = sitePoint p ∨ advance s.1 s.2 = sitePoint p) :
    ∃ c : Crossing n, crossedSide c = s := by
  obtain ⟨q, d⟩ := s
  rcases h with h | h
  · obtain ⟨z, hz⟩ := incidentSource_exists p d
    exact ⟨(z, d), Prod.ext (hz.trans h.symm) rfl⟩
  · obtain ⟨z, hz⟩ := incidentTarget_exists p d
    have hq : q = retreat (sitePoint p) d := by
      simpa using congrArg (fun r => retreat r d) h
    exact ⟨(z, d), Prod.ext (hz.trans hq.symm) rfl⟩

/-- Every boundary vertex of a crossed side is wired to the single vertex `none`. -/
def wiredFace (n : ℕ) (p : Point) : Option (Site n) :=
  if h : 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < n then
    some ⟨(⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩), by dsimp; omega⟩
  else none

theorem wiredFace_eq_some_iff {n : ℕ} {p : Point} {z : Site n} :
    wiredFace n p = some z ↔ p = sitePoint z := by
  unfold wiredFace
  split_ifs with h
  · obtain ⟨hx, hy, hs⟩ := h
    simp only [Option.some.injEq]
    constructor
    · intro he
      rw [← he]
      exact Prod.ext (by dsimp [sitePoint]; omega) (by dsimp [sitePoint]; omega)
    · intro he
      apply sitePoint_injective n
      rw [← he]
      exact Prod.ext (by dsimp [sitePoint]; omega) (by dsimp [sitePoint]; omega)
  · simp only [false_iff]
    rintro rfl
    have ⟨hx, hy, hs⟩ := z.property
    exact h (by dsimp [sitePoint]; omega)

theorem wiredFace_eq_none_iff {n : ℕ} {p : Point} (hp : InClosedTriangle n p) :
    wiredFace n p = none ↔ p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = n := by
  have ⟨hx, hy, hsum⟩ := hp
  unfold wiredFace
  split_ifs with h
  · have ⟨hx', hy', hsum'⟩ := h
    simp only [false_iff]
    omega
  · simp only [true_iff]
    omega

private def mark (p q : Point) : ℤ := if p = q then 1 else 0

/-- A bounded face has positive incidence at a side's source and negative incidence
    at its target. The exterior contributes no row. -/
def signedIncidence (p : Point) (s : Side) : ℤ :=
  mark s.1 p - mark (advance s.1 s.2) p

def faceBoundary (n : ℕ) : Matrix (Site n) (Crossing n) ℤ :=
  fun z c => signedIncidence (sitePoint z) (crossedSide c)

theorem faceBoundary_apply {n : ℕ} (z : Site n) (c : Crossing n) :
    faceBoundary n z c =
      (if (crossedSide c).1 = sitePoint z then 1 else 0) -
      (if advance (crossedSide c).1 c.2 = sitePoint z then 1 else 0) := rfl

theorem faceBoundary_apply_wired {n : ℕ} (z : Site n) (c : Crossing n) :
    faceBoundary n z c =
      (if wiredFace n (crossedSide c).1 = some z then 1 else 0) -
      (if wiredFace n (advance (crossedSide c).1 c.2) = some z then 1 else 0) := by
  simp only [wiredFace_eq_some_iff, faceBoundary_apply]

private theorem sum_direction (f : Direction → ℤ) :
    (∑ d, f d) = f horizontal + f vertical + f diagonal := by
  have h : (Finset.univ : Finset Direction) = {horizontal, vertical, diagonal} := by
    ext d
    cases d <;> simp
  simp [h, add_comm, add_left_comm]

private theorem source_injective {n : ℕ} (d : Direction) :
    Function.Injective (fun z : Down n => source (downPoint z) d) := by
  intro a b h
  apply downPoint_injective n
  simpa using congrArg (fun p => sourceBase p d) h

private theorem sum_mark_source {n : ℕ} (d : Direction) (p : Point) (f : Point → ℤ)
    (h : ∃ z : Down n, source (downPoint z) d = p) :
    (∑ z : Down n, mark (source (downPoint z) d) p * f (source (downPoint z) d)) = f p := by
  obtain ⟨z, hz⟩ := h
  rw [Finset.sum_eq_single z]
  · simp [mark, hz]
  · intro w _ hw
    have hwp : source (downPoint w) d ≠ p := fun he => hw (source_injective d (he.trans hz.symm))
    simp [mark, hwp]
  · simp

private theorem mark_advance (p q : Point) (d : Direction) :
    mark (advance p d) q = mark p (retreat q d) := by
  have h : advance p d = q ↔ p = retreat q d := by
    constructor
    · intro he
      simpa using congrArg (fun z => retreat z d) he
    · intro he
      rw [he, advance_retreat]
  simp [mark, h]

private theorem gram_direction {n : ℕ} (p q : Site n) (d : Direction) :
    (∑ z : Down n, faceBoundary n p (z, d) * faceBoundary n q (z, d)) =
      2 * mark (sitePoint p) (sitePoint q) - mark (advance (sitePoint p) d) (sitePoint q) -
        mark (retreat (sitePoint p) d) (sitePoint q) := by
  let f (a : Point) := signedIncidence (sitePoint q) (a, d)
  change (∑ z : Down n, (mark (source (downPoint z) d) (sitePoint p) -
      mark (advance (source (downPoint z) d) d) (sitePoint p)) * f (source (downPoint z) d)) = _
  simp only [sub_mul, Finset.sum_sub_distrib, mark_advance _ (sitePoint p) d]
  rw [sum_mark_source d _ f (incidentSource_exists p d),
      sum_mark_source d _ f (incidentTarget_exists p d)]
  simp only [f, signedIncidence, advance_retreat]
  ring

private theorem quadratic_bounds {a b : ℤ} (h : a ^ 2 + a * b + b ^ 2 = 1) :
    (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) := by
  have ha : 3 * a ^ 2 ≤ 4 := by nlinarith [sq_nonneg (a + 2 * b)]
  have hb : 3 * b ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * a + b)]
  have bound (t : ℤ) (ht : 3 * t ^ 2 ≤ 4) : -1 ≤ t ∧ t ≤ 1 := by
    constructor <;> by_contra! he
    · have ht' : t ≤ -2 := by omega
      nlinarith [mul_nonneg (show 0 ≤ -t - 2 by omega) (show 0 ≤ -t + 2 by omega)]
    · have ht' : 2 ≤ t := by omega
      nlinarith [mul_nonneg (show 0 ≤ t - 2 by omega) (show 0 ≤ t + 2 by omega)]
  exact ⟨bound a ha, bound b hb⟩

/-- The six oriented displacements around a point are precisely the quadratic neighbors. -/
theorem neighbor_iff_steps (p q : Point) :
    (p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 = 1 ↔
      ∃ d, advance p d = q ∨ retreat p d = q := by
  constructor
  · intro h
    have ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩ := quadratic_bounds h
    interval_cases ha : (p.1 - q.1) <;> interval_cases hb : (p.2 - q.2) <;> norm_num at h
    all_goals
      first
      | exact ⟨horizontal, Or.inl (Prod.ext (by simp [advance, offset]; omega) (by simp [advance, offset]; omega))⟩
      | exact ⟨horizontal, Or.inr (Prod.ext (by simp [retreat, offset]; omega) (by simp [retreat, offset]; omega))⟩
      | exact ⟨vertical, Or.inl (Prod.ext (by simp [advance, offset]; omega) (by simp [advance, offset]; omega))⟩
      | exact ⟨vertical, Or.inr (Prod.ext (by simp [retreat, offset]; omega) (by simp [retreat, offset]; omega))⟩
      | exact ⟨diagonal, Or.inl (Prod.ext (by simp [advance, offset]; omega) (by simp [advance, offset]; omega))⟩
      | exact ⟨diagonal, Or.inr (Prod.ext (by simp [retreat, offset]; omega) (by simp [retreat, offset]; omega))⟩
  · rintro ⟨d, h | h⟩ <;> rw [← h] <;> cases d <;> simp [advance, retreat, offset]

private def step (p : Point) (e : Direction × Bool) : Point :=
  if e.2 then advance p e.1 else retreat p e.1

private theorem step_injective (p : Point) : Function.Injective (step p) := by
  rintro ⟨d, a⟩ ⟨e, b⟩ h
  cases d <;> cases e <;> cases a <;> cases b <;>
    simp [step, advance, retreat, offset, Prod.mk.injEq] at h ⊢ <;> omega

private theorem sum_steps (p q : Point) :
    (∑ e : Direction × Bool, mark (step p e) q) =
      if (p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 = 1
        then 1 else 0 := by
  simp only [neighbor_iff_steps p q]
  split_ifs with h
  · obtain ⟨d, hd | hd⟩ := h
    all_goals
      have hs : ∃ e : Direction × Bool, step p e = q := by
        first | exact ⟨(d, true), hd⟩ | exact ⟨(d, false), hd⟩
      obtain ⟨e, he⟩ := hs
      rw [Finset.sum_eq_single e]
      · simp [mark, he]
      · intro w _ hw
        have hne : step p w ≠ q := fun hq => hw (step_injective p (hq.trans he.symm))
        simp [mark, hne]
      · simp
  · apply Finset.sum_eq_zero
    rintro ⟨d, b⟩ _
    have hne : step p (d, b) ≠ q := by
      intro he
      apply h
      cases b
      · exact ⟨d, Or.inr he⟩
      · exact ⟨d, Or.inl he⟩
    simp [mark, hne]

/-- The integer Dirichlet matrix on the strict triangular sites. -/
def dirichlet (n : ℕ) : Matrix (Site n) (Site n) ℤ := fun x y =>
  let a := (x.val.1.val : ℤ) - y.val.1.val
  let b := (x.val.2.val : ℤ) - y.val.2.val
  if x = y then 6 else if a ^ 2 + a * b + b ^ 2 = 1 then -1 else 0

/-- The signed bounded-face Gram matrix is the integer Dirichlet matrix, for every `n`. -/
theorem faceBoundary_gram (n : ℕ) :
    faceBoundary n * (faceBoundary n).transpose = dirichlet n := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [Fintype.sum_prod_type_right]
  simp only [gram_direction, Finset.sum_sub_distrib]
  have hsteps := sum_steps (sitePoint p) (sitePoint q)
  rw [Fintype.sum_prod_type] at hsteps
  simp only [Fintype.sum_bool, step, Bool.false_eq_true, if_false, if_true, Finset.sum_add_distrib]
    at hsteps
  rw [sum_direction (fun _ => 2 * mark (sitePoint p) (sitePoint q))]
  have hdiag : sitePoint p = sitePoint q ↔ p = q := (sitePoint_injective n).eq_iff
  change (∑ d, mark (advance (sitePoint p) d) (sitePoint q)) +
    (∑ d, mark (retreat (sitePoint p) d) (sitePoint q)) =
      (if ((p.val.1.val : ℤ) - q.val.1.val) ^ 2 +
        ((p.val.1.val : ℤ) - q.val.1.val) * ((p.val.2.val : ℤ) - q.val.2.val) +
        ((p.val.2.val : ℤ) - q.val.2.val) ^ 2 = 1 then 1 else 0) at hsteps
  unfold dirichlet
  dsimp only
  by_cases hpq : p = q
  · subst q
    norm_num at hsteps
    rw [show mark (sitePoint p) (sitePoint p) = 1 by simp [mark], if_pos rfl]
    omega
  · rw [show mark (sitePoint p) (sitePoint q) = 0 from if_neg (hdiag.not.mpr hpq), if_neg hpq]
    split_ifs with h <;> simp only [h, if_true, if_false] at hsteps <;> omega

end OMA.TriangleFaceIncidence
end

section
namespace OMA.TriangleFaceIncidence

open OMA.S_oeis_a351888 (V R G)
open Direction
open scoped BigOperators

private theorem cell_ext {n : ℕ} {a b : V n}
    (hi : a.1.val = b.1.val) (hj : a.2.val = b.2.val) : a = b := by
  obtain ⟨i, j⟩ := a
  obtain ⟨i', j'⟩ := b
  have he : i = i' := Fin.ext hi
  subst i'
  have he' : j = j' := Fin.ext hj
  subst j'
  rfl

/-- `D_(x,y)` has row `n-1-y` and column `2*x+1`. -/
def downCell {n : ℕ} (z : Down n) : V n :=
  let r : Fin n := ⟨n - 1 - z.val.2.val, by have h := z.property; omega⟩
  ⟨r, ⟨2 * z.val.1.val + 1, by dsimp [r]; have h := z.property; omega⟩⟩

/-- The three up cells across the sides of `D_(x,y)` are `U_(x,y+1)`,
    `U_(x+1,y)` and `U_(x,y)`, respectively. -/
def upCell {n : ℕ} (c : Crossing n) : V n :=
  let z := c.1
  let r : Fin n := ⟨n - 1 - z.val.2.val - (if c.2 = horizontal then 1 else 0),
    by have h := z.property; omega⟩
  ⟨r, ⟨2 * (z.val.1.val + if c.2 = vertical then 1 else 0), by
    have h := z.property
    obtain ⟨z, d⟩ := c
    cases d <;> simp [r, z] <;> omega⟩⟩

private theorem downCell_injective (n : ℕ) : Function.Injective (@downCell n) := by
  intro a b h
  have hi := congrArg (fun v : V n => v.1.val) h
  have hj := congrArg (fun v : V n => v.2.val) h
  have ha := a.property
  have hb := b.property
  dsimp [downCell] at hi hj
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> omega

private theorem downCell_mod {n : ℕ} (z : Down n) : (downCell z).2.val % 2 = 1 := by
  dsimp [downCell]
  omega

private theorem upCell_mod {n : ℕ} (c : Crossing n) : (upCell c).2.val % 2 = 0 := by
  dsimp [upCell]
  omega

/-- The primal edge going through the specified mesh side. -/
def primalPair {n : ℕ} (c : Crossing n) : Sym2 (V n) := s(downCell c.1, upCell c)

theorem primalPair_mem {n : ℕ} (c : Crossing n) : primalPair c ∈ (G n).edgeSet := by
  obtain ⟨z, d⟩ := c
  rw [primalPair, SimpleGraph.mem_edgeSet, G, SimpleGraph.fromRel_adj]
  refine ⟨fun he => ?_, ?_⟩
  · have h := congrArg (fun v : V n => v.2.val % 2) he
    rw [downCell_mod, upCell_mod] at h
    contradiction
  · have h := z.property
    cases d
    · right
      right
      simp [downCell, upCell]
      omega
    · left
      left
      simp [downCell, upCell]
      omega
    · right
      left
      simp [downCell, upCell]

private theorem primalPair_injective (n : ℕ) : Function.Injective (@primalPair n) := by
  rintro ⟨a, d⟩ ⟨b, e⟩ h
  change s(downCell a, upCell (a, d)) = s(downCell b, upCell (b, e)) at h
  rcases Sym2.eq_iff.mp h with ⟨hd, hu⟩ | ⟨hd, _⟩
  · have h := downCell_injective n hd
    subst b
    have hr := congrArg (fun v : V n => v.1.val) hu
    have hc := congrArg (fun v : V n => v.2.val) hu
    have ha := a.property
    cases d <;> cases e <;> first
    | rfl
    | exfalso
      simp [upCell] at hr hc <;> omega
  · exfalso
    have h := congrArg (fun v : V n => v.2.val % 2) hd
    rw [downCell_mod, upCell_mod] at h
    contradiction

private def downOf {n : ℕ} (v : V n) (hv : v.2.val % 2 = 1) : Down n :=
  ⟨(⟨v.2.val / 2, by have := v.2.isLt; have := v.1.isLt; omega⟩,
    ⟨n - 1 - v.1.val, by have := v.1.isLt; omega⟩), by
      dsimp
      have := v.2.isLt
      have := v.1.isLt
      omega⟩

private theorem downCell_downOf {n : ℕ} (v : V n) (hv : v.2.val % 2 = 1) :
    downCell (downOf v hv) = v := by
  have := v.1.isLt
  apply cell_ext <;> dsimp [downCell, downOf] <;> omega

private theorem primalPair_of_rel {n : ℕ} {a b : V n} (h : R n a b) :
    ∃ c : Crossing n, primalPair c = s(a, b) := by
  have hai := a.1.isLt
  have hbi := b.1.isLt
  rcases h with ⟨hi, hj⟩ | ⟨hi, hb, hj⟩
  · by_cases hb : b.2.val % 2 = 1
    · refine ⟨(downOf b hb, diagonal), Sym2.eq_iff.mpr (Or.inr ⟨downCell_downOf b hb, ?_⟩)⟩
      apply cell_ext <;> simp [upCell, downOf] <;> omega
    · have ha : a.2.val % 2 = 1 := by omega
      refine ⟨(downOf a ha, vertical), Sym2.eq_iff.mpr (Or.inl ⟨downCell_downOf a ha, ?_⟩)⟩
      apply cell_ext <;> simp [upCell, downOf] <;> omega
  · refine ⟨(downOf b hb, horizontal), Sym2.eq_iff.mpr (Or.inr ⟨downCell_downOf b hb, ?_⟩)⟩
    apply cell_ext <;> simp [upCell, downOf] <;> omega

def primalEdge {n : ℕ} (c : Crossing n) : (G n).edgeSet := ⟨primalPair c, primalPair_mem c⟩

/-- The side labels enumerate precisely the undirected edges of the given cell graph. -/
noncomputable def primalEdgeEquiv (n : ℕ) : Crossing n ≃ (G n).edgeSet :=
  Equiv.ofBijective (@primalEdge n) (by
    constructor
    · intro c d h
      exact primalPair_injective n (congrArg Subtype.val h)
    · rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, G, SimpleGraph.fromRel_adj] at he
        rcases he.2 with h | h
        · obtain ⟨c, hc⟩ := primalPair_of_rel h
          exact ⟨c, Subtype.ext hc⟩
        · obtain ⟨c, hc⟩ := primalPair_of_rel h
          exact ⟨c, Subtype.ext (hc.trans (Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)))⟩)

@[simp] theorem primalEdgeEquiv_apply {n : ℕ} (c : Crossing n) :
    primalEdgeEquiv n c = primalEdge c := rfl

/-- Direct the primal edge so the source of its crossed side is on the left. -/
def primalTail {n : ℕ} (c : Crossing n) : V n :=
  if c.2 = horizontal then downCell c.1 else upCell c

def primalHead {n : ℕ} (c : Crossing n) : V n :=
  if c.2 = horizontal then upCell c else downCell c.1

theorem primalPair_eq_tail_head {n : ℕ} (c : Crossing n) :
    primalPair c = s(primalTail c, primalHead c) := by
  by_cases h : c.2 = horizontal <;> simp [primalPair, primalTail, primalHead, h]

/-- The signed face boundary, with columns indexed by the actual primal edge set. -/
noncomputable def primalFaceBoundary (n : ℕ) : Matrix (Site n) ((G n).edgeSet) ℤ :=
  fun z e => faceBoundary n z ((primalEdgeEquiv n).symm e)

theorem primalFaceBoundary_apply_equiv {n : ℕ} (z : Site n) (c : Crossing n) :
    primalFaceBoundary n z (primalEdgeEquiv n c) = faceBoundary n z c := by
  unfold primalFaceBoundary
  rw [Equiv.symm_apply_apply]

theorem primalFaceBoundary_gram (n : ℕ) [Fintype (G n).edgeSet] :
    primalFaceBoundary n * (primalFaceBoundary n).transpose = dirichlet n := by
  ext p q
  have h := congrArg (fun m : Matrix (Site n) (Site n) ℤ => m p q) (faceBoundary_gram n)
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h ⊢
  rw [← h]
  exact (Fintype.sum_equiv (primalEdgeEquiv n) _ _ (fun c => by
    rw [primalFaceBoundary_apply_equiv, primalFaceBoundary_apply_equiv])).symm

end OMA.TriangleFaceIncidence
end

section
namespace OMA.TriangleFaceIncidence

open OMA.S_oeis_a351888 (V G)
open Direction
open scoped BigOperators

/-- The oriented vertex-edge incidence, positive at the head and negative at the tail. -/
def primalIncidence (n : ℕ) : Matrix (V n) (Crossing n) ℤ := fun v c =>
  (if primalHead c = v then 1 else 0) - (if primalTail c = v then 1 else 0)

private def cellCode {n : ℕ} (v : V n) : Point := (v.1.val, v.2.val)

private theorem cellCode_injective (n : ℕ) : Function.Injective (@cellCode n) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hi := congrArg Prod.fst h
  have hj := congrArg Prod.snd h
  dsimp [cellCode] at hi hj
  have he : i = i' := Fin.ext (by exact_mod_cast hi)
  subst i'
  have he' : j = j' := Fin.ext (by exact_mod_cast hj)
  subst j'
  rfl

private def tailCode (n : ℕ) (p : Point) : Direction → Point
  | horizontal => (n - p.2, 2 * p.1 + 1)
  | vertical => (n - 1 - p.2, 2 * p.1)
  | diagonal => (n - p.2, 2 * p.1)

private def headCode (n : ℕ) (p : Point) : Direction → Point
  | horizontal => (n - 1 - p.2, 2 * p.1)
  | vertical => (n - 1 - p.2, 2 * p.1 - 1)
  | diagonal => (n - p.2, 2 * p.1 + 1)

private theorem primalTail_code {n : ℕ} (c : Crossing n) :
    cellCode (primalTail c) = tailCode n (crossedSide c).1 (crossedSide c).2 := by
  obtain ⟨z, d⟩ := c
  have hz := z.property
  cases d <;> simp [cellCode, primalTail, tailCode, crossedSide, source, downPoint,
    downCell, upCell, Prod.mk.injEq] <;> omega

private theorem primalHead_code {n : ℕ} (c : Crossing n) :
    cellCode (primalHead c) = headCode n (crossedSide c).1 (crossedSide c).2 := by
  obtain ⟨z, d⟩ := c
  have hz := z.property
  cases d <;> simp [cellCode, primalHead, headCode, crossedSide, source, downPoint,
    downCell, upCell, Prod.mk.injEq] <;> omega

private def incidentSource (p : Point) (d : Direction) (outgoing : Bool) : Point :=
  if outgoing then p else retreat p d

private theorem incidentCrossing_exists {n : ℕ} (p : Site n) (d : Direction) (b : Bool) :
    ∃ c : Crossing n, crossedSide c = (incidentSource (sitePoint p) d b, d) := by
  apply crossedSide_exists_of_incident p
  cases b
  · exact Or.inr (advance_retreat _ _)
  · exact Or.inl rfl

private noncomputable def incidentCrossing {n : ℕ} (p : Site n) (d : Direction)
    (b : Bool) : Crossing n := (incidentCrossing_exists p d b).choose

private theorem incidentCrossing_spec {n : ℕ} (p : Site n) (d : Direction) (b : Bool) :
    crossedSide (incidentCrossing p d b) = (incidentSource (sitePoint p) d b, d) :=
  (incidentCrossing_exists p d b).choose_spec

private theorem incidentCrossing_dir {n : ℕ} (p : Site n) (d : Direction) (b : Bool) :
    (incidentCrossing p d b).2 = d := congrArg Prod.snd (incidentCrossing_spec p d b)

private theorem source_eq_iff_target_eq (a p : Point) (d : Direction) :
    advance a d = p ↔ a = retreat p d := by
  constructor
  · intro h
    simpa using congrArg (fun q => retreat q d) h
  · intro h
    rw [h, advance_retreat]

private theorem sum_endpoint {n : ℕ} (p : Site n) (d : Direction) (b : Bool)
    (f : Crossing n → ℤ) :
    (∑ z : Down n, (if (crossedSide (z, d)).1 = incidentSource (sitePoint p) d b
      then f (z, d) else 0)) = f (incidentCrossing p d b) := by
  let c := incidentCrossing p d b
  have hd : c.2 = d := incidentCrossing_dir p d b
  have hc : (c.1, d) = c := Prod.ext rfl hd.symm
  have hs := congrArg Prod.fst (incidentCrossing_spec p d b)
  rw [Finset.sum_eq_single c.1]
  · rw [hc, if_pos hs]
  · intro z _ hz
    apply if_neg
    intro he
    have hside : crossedSide (z, d) = crossedSide c :=
      Prod.ext (he.trans hs.symm) hd.symm
    exact hz (congrArg Prod.fst (crossedSide_injective n hside))
  · simp

private theorem incidence_sum_direction {n : ℕ} (v : V n) (p : Site n) (d : Direction) :
    (∑ z : Down n, primalIncidence n v (z, d) * faceBoundary n p (z, d)) =
      primalIncidence n v (incidentCrossing p d true) -
        primalIncidence n v (incidentCrossing p d false) := by
  simp only [faceBoundary_apply, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    source_eq_iff_target_eq _ (sitePoint p) d]
  exact congrArg₂ (· - ·)
    (sum_endpoint p d true (primalIncidence n v))
    (sum_endpoint p d false (primalIncidence n v))

private theorem boundary_sum_direction (f : Direction → ℤ) :
    (∑ d, f d) = f horizontal + f vertical + f diagonal := by
  have h : (Finset.univ : Finset Direction) = {horizontal, vertical, diagonal} := by
    ext d
    cases d <;> simp
  simp [h, add_comm, add_left_comm]

/-- The six primal edges around each bounded face form a signed cycle. -/
theorem primalIncidence_mul_faceBoundary_transpose (n : ℕ) :
    primalIncidence n * (faceBoundary n).transpose = 0 := by
  ext v p
  rw [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_prod_type_right]
  simp only [Matrix.transpose_apply, incidence_sum_direction]
  rw [boundary_sum_direction]
  have heq : ∀ a b : V n, a = b ↔ cellCode a = cellCode b :=
    fun _ _ => (cellCode_injective n).eq_iff.symm
  simp only [primalIncidence, heq, primalTail_code, primalHead_code, incidentCrossing_spec,
    incidentSource, Bool.false_eq_true, if_false, if_true, tailCode, headCode, retreat, offset]
  ring_nf

private theorem primalHead_adj_primalTail {n : ℕ} (c : Crossing n) :
    (G n).Adj (primalHead c) (primalTail c) := by
  have h := primalPair_mem c
  rw [primalPair_eq_tail_head, SimpleGraph.mem_edgeSet] at h
  exact h.symm

private theorem signed_incidence_product {n : ℕ} (c : Crossing n) (u v : V n)
    [DecidableRel (G n).Adj] :
    primalIncidence n u c * primalIncidence n v c =
      (if u = v then 1 else -1) *
        ((G n).incMatrix ℤ u (primalPair c) * (G n).incMatrix ℤ v (primalPair c)) := by
  have hadj := primalHead_adj_primalTail c
  have hne := hadj.ne
  simp only [primalIncidence, SimpleGraph.incMatrix_apply', primalPair_eq_tail_head,
    SimpleGraph.mk'_mem_incidenceSet_iff, hadj.symm, true_and]
  by_cases huv : u = v
  · subst v
    by_cases hh : primalHead c = u <;> by_cases ht : primalTail c = u <;>
      simp_all [eq_comm]
  · by_cases hu₁ : primalHead c = u <;> by_cases hu₂ : primalTail c = u <;>
      by_cases hv₁ : primalHead c = v <;> by_cases hv₂ : primalTail c = v <;>
      simp_all [eq_comm]

private theorem unsigned_incidence_sum {n : ℕ} (u v : V n) [DecidableRel (G n).Adj] :
    (∑ c : Crossing n, (G n).incMatrix ℤ u (primalPair c) *
        (G n).incMatrix ℤ v (primalPair c)) =
      ((G n).incMatrix ℤ * ((G n).incMatrix ℤ).transpose) u v := by
  let f (e : Sym2 (V n)) := (G n).incMatrix ℤ u e * (G n).incMatrix ℤ v e
  change (∑ c : Crossing n, f (primalPair c)) = _
  rw [Matrix.mul_apply]
  change (∑ c : Crossing n, f (primalPair c)) = ∑ e, f e
  calc
    _ = ∑ e : (G n).edgeSet, f e.val := Fintype.sum_equiv (primalEdgeEquiv n) _ _ (fun _ => rfl)
    _ = ∑ e ∈ Finset.univ.filter (· ∈ (G n).edgeSet), f e := by
      simpa only [Finset.subtype_univ] using
        (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := (· ∈ (G n).edgeSet)) f)
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs with he
      · rfl
      · simp [f, (G n).incMatrix_of_notMem_incidenceSet (a := u) (R := ℤ)
          (fun h => he h.1)]

/-- The oriented primal incidence has the usual unweighted graph Laplacian as its Gram matrix. -/
theorem primalIncidence_gram (n : ℕ) [DecidableRel (G n).Adj] :
    primalIncidence n * (primalIncidence n).transpose = (G n).lapMatrix ℤ := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signed_incidence_product,
    ← Finset.mul_sum]
  rw [unsigned_incidence_sum, (G n).incMatrix_mul_transpose, Matrix.of_apply]
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases h : u = v
  · subst v
    simp
  · by_cases ha : (G n).Adj u v <;> simp [h, ha]



end OMA.TriangleFaceIncidence
end

section
namespace TriangleSplit
open OMA.S_oeis_a351888 OMA.TriangleFaceIncidence
open Direction TriangleTreeMinor

def treeCross {n : ℕ} (v : Nonroot n) : Crossing n :=
  let j := v.val.2.val
  let k := if j = 0 then 0 else (j-1)/2
  let d := if j = 0 then diagonal else if j = 1 then horizontal else if j % 2 = 0 then vertical else diagonal
  have hr := v.property
  have hn := v.val.1.isLt
  have hj := v.val.2.isLt
  (⟨(⟨k, by dsimp [k,j]; split <;> omega⟩, ⟨n-1-v.val.1.val, by omega⟩), by
    dsimp [k,j]; split <;> omega⟩, d)

def cotreeCross {n : ℕ} (s : Site n) : Crossing n :=
  (⟨(s.val.1, ⟨s.val.2.val - 1, by have := s.val.2.isLt; omega⟩), by
    dsimp; have := s.property; omega⟩, horizontal)

def classify {n : ℕ} (c : Crossing n) : Nonroot n ⊕ Site n :=
  let z := c.1
  let row := n-1-z.val.2.val
  have hz := z.property
  have hr : row < n := by dsimp [row]; omega
  have hpos : row ≠ 0 := by dsimp [row]; omega
  match c.2 with
  | horizontal => if h : z.val.1.val = 0 then
      Sum.inl ⟨⟨⟨row, hr⟩, ⟨1, by dsimp; omega⟩⟩, hpos⟩
    else Sum.inr ⟨(z.val.1, ⟨z.val.2.val + 1, by omega⟩), by dsimp; omega⟩
  | vertical => Sum.inl ⟨⟨⟨row, hr⟩, ⟨2*z.val.1.val+2, by dsimp [row]; omega⟩⟩, hpos⟩
  | diagonal => Sum.inl ⟨⟨⟨row, hr⟩, ⟨if z.val.1.val = 0 then 0 else 2*z.val.1.val+1, by
      dsimp [row]; split <;> omega⟩⟩, hpos⟩

private theorem crossing_ext {n : ℕ} {a b : Crossing n} (hx : a.1.val.1.val = b.1.val.1.val)
    (hy : a.1.val.2.val = b.1.val.2.val) (hd : a.2 = b.2) : a = b :=
  Prod.ext (Subtype.ext (Prod.ext (Fin.ext hx) (Fin.ext hy))) hd

private theorem classify_tree {n : ℕ} (v : Nonroot n) : classify (treeCross v) = Sum.inl v := by
  have hi := v.val.1.isLt
  have hj := v.val.2.isLt
  by_cases hz : v.val.2.val = 0
  · simp [treeCross, classify, hz]
    apply Subtype.ext; apply TriangleCotree.vertex_ext <;> dsimp <;> omega
  by_cases ho : v.val.2.val = 1
  · simp [treeCross, classify, ho]
    apply Subtype.ext; apply TriangleCotree.vertex_ext <;> dsimp <;> omega
  by_cases he : v.val.2.val % 2 = 0
  · simp only [treeCross, hz, ho, he, if_false, if_true, classify, Sum.inl.injEq]
    apply Subtype.ext; apply TriangleCotree.vertex_ext <;> dsimp <;> omega
  · have hk : (v.val.2.val - 1) / 2 ≠ 0 := by omega
    simp only [treeCross, hz, ho, he, if_false, classify, hk, Sum.inl.injEq]
    apply Subtype.ext; apply TriangleCotree.vertex_ext <;> dsimp <;> omega

private theorem classify_cotree {n : ℕ} (s : Site n) : classify (cotreeCross s) = Sum.inr s := by
  have hs := s.property
  have hx : s.val.1.val ≠ 0 := by omega
  simp only [cotreeCross, classify, hx, ↓reduceDIte, Sum.inr.injEq]
  apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
  · rfl
  · dsimp; omega

private theorem rebuild {n : ℕ} (c : Crossing n) : Sum.elim treeCross cotreeCross (classify c) = c := by
  obtain ⟨z,d⟩ := c
  have hz := z.property
  cases d with
  | horizontal =>
    by_cases hx : z.val.1.val = 0
    · apply crossing_ext <;> simp [classify, hx, treeCross]; omega
    · simp [classify, hx, Sum.elim, cotreeCross]
  | vertical =>
    have h₁ : 2*z.val.1.val+2 ≠ 1 := by omega
    have he : (2*z.val.1.val+2)%2 = 0 := by omega
    apply crossing_ext <;> simp [classify, treeCross, h₁, he] <;> omega
  | diagonal =>
    apply crossing_ext <;> by_cases hx : z.val.1.val = 0 <;> simp [classify, treeCross, hx] <;> omega

def crossingEquiv (n : ℕ) : Nonroot n ⊕ Site n ≃ Crossing n where
  toFun := Sum.elim treeCross cotreeCross
  invFun := classify
  left_inv := fun x => by cases x with | inl v => exact classify_tree v | inr s => exact classify_cotree s
  right_inv := rebuild

theorem cotree_side {n : ℕ} (s : Site n) : crossedSide (cotreeCross s) = (sitePoint s, horizontal) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  have hs := s.property
  dsimp [crossedSide, cotreeCross, source, downPoint, sitePoint]
  omega

theorem cotree_boundary {n : ℕ} (e s : Site n) :
    faceBoundary n s (cotreeCross e) = TriangleCotree.minor n e s := by
  rw [faceBoundary_apply, cotree_side]
  have hh : advance (sitePoint e) horizontal = sitePoint s ↔
      e.val.1.val + 1 = s.val.1.val ∧ e.val.2 = s.val.2 := by
    simp [advance, sitePoint, offset, Prod.ext_iff, Fin.ext_iff]
    omega
  have hd : (cotreeCross e).2 = horizontal := rfl
  simp only [TriangleCotree.minor, (sitePoint_injective n).eq_iff, hd, hh]

end TriangleSplit
end

section
namespace TriangleSplit
open OMA.S_oeis_a351888 OMA.TriangleFaceIncidence TriangleTreeMinor

private theorem endpoints {n : ℕ} (v : Nonroot n) :
    s(primalHead (treeCross v), primalTail (treeCross v)) = s(v.val, parent v) := by
  have hr := v.val.1.isLt
  have hj := v.val.2.isLt
  have hp := v.property
  apply Sym2.eq_iff.mpr
  by_cases hz : v.val.2.val = 0
  · simp only [treeCross, parent, if_pos hz]
    right; constructor <;> apply TriangleCotree.vertex_ext <;>
      simp [primalHead, primalTail, downCell, upCell] <;> omega
  by_cases ho : v.val.2.val = 1
  · simp only [treeCross, parent, if_neg hz, if_pos ho]
    right; constructor <;> apply TriangleCotree.vertex_ext <;>
      simp [primalHead, primalTail, downCell, upCell] <;> omega
  by_cases he : v.val.2.val % 2 = 0
  · simp only [treeCross, parent, if_neg hz, if_neg ho, if_pos he]
    right; constructor <;> apply TriangleCotree.vertex_ext <;>
      simp [primalHead, primalTail, downCell, upCell] <;> omega
  · simp only [treeCross, parent, if_neg hz, if_neg ho, if_neg he]
    left; constructor <;> apply TriangleCotree.vertex_ext <;>
      simp [primalHead, primalTail, downCell, upCell] <;> omega

def orientation {n : ℕ} (v : Nonroot n) : ℤ := if primalHead (treeCross v) = v.val then 1 else -1

theorem tree_incidence {n : ℕ} (i j : Nonroot n) :
    primalIncidence n i.val (treeCross j) = treeMinor n i j * orientation j := by
  have hn : parent j ≠ j.val := fun e => (height_parent j).ne (congrArg height e)
  unfold primalIncidence orientation treeMinor
  rcases Sym2.eq_iff.mp (endpoints j) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;>
    by_cases hij : i = j
  all_goals split_ifs <;> grind [Subtype.ext_iff]

theorem tree_unit (n : ℕ) : IsUnit (((primalIncidence n).submatrix Subtype.val (@treeCross n)).det) := by
  have he : (primalIncidence n).submatrix Subtype.val (@treeCross n) =
      treeMinor n * Matrix.diagonal orientation := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact tree_incidence i j
  rw [he, Matrix.det_mul, treeMinor_det, one_mul, Matrix.det_diagonal]
  apply IsUnit.prod_univ_iff.mpr
  intro i
  unfold orientation
  split <;> simp

end TriangleSplit
end

section
namespace OMA.TriangleFaceIncidence

open OMA.S_oeis_a351888 (V G a)
open TriangleTreeMinor (Nonroot)

private def topCell {n : ℕ} (hn : 0 < n) : V n :=
  ⟨⟨0, hn⟩, ⟨0, by change 0 < 1; omega⟩⟩

private theorem row_ne_zero_iff {n : ℕ} (hn : 0 < n) (v : V n) :
    v.1.val ≠ 0 ↔ v ≠ topCell hn := by
  apply not_congr
  constructor
  · rintro h
    obtain ⟨i, j⟩ := v
    have hi : i = (topCell hn).1 := Fin.ext h
    cases hi
    have hj : j = (topCell hn).2 := Fin.ext (by have := j.isLt; dsimp [topCell] at *; omega)
    cases hj
    rfl
  · intro h
    exact congrArg (fun z : V n => z.1.val) h

/-- The oriented primal incidence with the unique row-zero cell deleted. -/
def reducedPrimalIncidence (n : ℕ) : Matrix (Nonroot n) (Crossing n) ℤ :=
  (primalIncidence n).submatrix Subtype.val id

/-- The determinant of the reduced primal Gram matrix counts spanning trees. -/
theorem reducedPrimalIncidence_gram_det (n : ℕ) (hn : 0 < n) :
    (reducedPrimalIncidence n * (reducedPrimalIncidence n).transpose).det = (a n : ℤ) := by
  let base := LinearOrder.lift' (Fintype.equivFin (V n)) (Fintype.equivFin (V n)).injective
  let order : LinearOrder (V n) :=
    { base with
      toDecidableEq := inferInstance
      compare_eq_compareOfLessAndEq := by
        intro x y
        rw [@LinearOrder.compare_eq_compareOfLessAndEq _ base]
        exact congrArg (fun d => @compareOfLessAndEq _ x y base.toLT
          (base.toDecidableLT x y) d) (Subsingleton.elim _ _) }
  classical
  let e : Nonroot n ≃ {v : V n // v ≠ topCell hn} :=
    Equiv.subtypeEquivRight (row_ne_zero_iff hn)
  have he : (reducedPrimalIncidence n * (reducedPrimalIncidence n).transpose) =
      ((G n).reducedLapMatrix ℤ (topCell hn)).submatrix e e := by
    rw [reducedPrimalIncidence, Matrix.transpose_submatrix, ← Matrix.submatrix_mul _ _ _ id _
      Function.bijective_id, primalIncidence_gram]
    rfl
  rw [he, Matrix.det_submatrix_equiv_self]
  exact (G n).det_reducedLapMatrix_eq_natCard_spanningTrees (topCell hn)

/-- The sequence counts trees by the reduced oriented primal incidence Gram determinant. -/
theorem a_eq_reducedPrimalIncidence_gram_natAbs (n : ℕ) (hn : 0 < n) :
    let D : Matrix (Nonroot n) (Crossing n) ℤ := (primalIncidence n).submatrix Subtype.val id
    a n = (D * D.transpose).det.natAbs := by
  change a n = (reducedPrimalIncidence n * (reducedPrimalIncidence n).transpose).det.natAbs
  rw [reducedPrimalIncidence_gram_det n hn, Int.natAbs_natCast]

end OMA.TriangleFaceIncidence
end

section
namespace TriangleDuality
open Matrix OMA.S_oeis_a351888 OMA.TriangleFaceIncidence TriangleTreeMinor TriangleSplit

theorem tree_count (n : ℕ) (hn : 0 < n) : a n = (dirichlet n).det.natAbs := by
  let D : Matrix (Nonroot n) (Crossing n) ℤ := (primalIncidence n).submatrix Subtype.val id
  let Z := (faceBoundary n)ᵀ
  let e := crossingEquiv n
  let T := D.submatrix id treeCross
  let C := D.submatrix id cotreeCross
  let A := Z.submatrix treeCross id
  let F := Z.submatrix cotreeCross id
  have hD : fromCols T C = D.submatrix id e := by
    ext i j; cases j <;> rfl
  have hZ : fromRows A F = Z.submatrix e id := by
    ext i j; cases i <;> rfl
  have hF : F = TriangleCotree.minor n := by
    ext i j; exact cotree_boundary i j
  have hz : D * Z = 0 := by
    ext i j
    exact congrArg (fun M : Matrix (V n) (Site n) ℤ => M i.val j) (primalIncidence_mul_faceBoundary_transpose n)
  have hprod : T * A + C * F = 0 := by
    rw [← fromCols_mul_fromRows, hD, hZ, submatrix_mul_equiv, hz]; rfl
  have hu : IsUnit F.det := by rw [hF, TriangleCotree.minor_det]; exact isUnit_one
  have he := TriangleCycleGram.complementary_gram T C A F (tree_unit n) hu hprod
  dsimp only at he
  rw [hD, hZ] at he
  change (D.submatrix id e * Dᵀ.submatrix e id).det =
    (Zᵀ.submatrix id e * Z.submatrix e id).det at he
  rw [submatrix_mul_equiv D Dᵀ id e id, submatrix_mul_equiv Zᵀ Z id e id,
    submatrix_id_id, submatrix_id_id] at he
  rw [a_eq_reducedPrimalIncidence_gram_natAbs n hn]
  change (D * Dᵀ).det.natAbs = (dirichlet n).det.natAbs
  rw [he]
  change (faceBoundary n * (faceBoundary n)ᵀ).det.natAbs = _
  rw [faceBoundary_gram]

end TriangleDuality
end

theorem OMA.solution : OMA.R_oeis_a351888_R1_H1_R1.H1 :=
  TriangleDuality.tree_count
