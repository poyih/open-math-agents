import OMAStatements.S_mo_351720
import Mathlib.Order.Filter.Cofinite

open Function

namespace OMA.P_mo_351720

open OMA.S_mo_351720

universe u

private lemma laws_power (R X : Type u) : Laws (power R X) := by
  refine ⟨fun x => rfl, fun W => rfl⟩

private lemma nontrivial_eq_of_forall_apply_eq {R X : Type u} [Nontrivial R]
    {x₁ x₂ : X} (h : ∀ t : X → R, t x₁ = t x₂) : x₁ = x₂ := by
  classical
  obtain ⟨r₀, r₁, hr⟩ := exists_pair_ne R
  by_contra hne
  have h1 := h (fun x => if x = x₁ then r₀ else r₁)
  simp [Ne.symm hne] at h1
  exact hr h1

private lemma pmap_iff {R X Y : Type u} [Nontrivial R] (f : (X → R) → (Y → R)) :
    PMap f ↔ ∃! g : Y → X, ∀ t, f t = t ∘ g := by
  constructor
  · intro hf
    have hpt : ∀ y : Y, ∃! x : X, ∀ t : X → R, f t y = t x := by
      intro y
      classical
      obtain ⟨r₀, r₁, hr⟩ := exists_pair_ne R
      let e : (X → R) → R := fun t => f t y
      have he : ∀ w : D R (X → R), e (power R X w) = w e := fun w => congrFun (hf w) y
      have hex : ∃ x : X, ∀ t : X → R, e t = t x := by
        by_contra hno
        push Not at hno
        have hconst : e (fun _ => r₀) = r₀ := he (fun _ => r₀)
        let w : D R (X → R) := fun u => if u = e then r₁ else r₀
        have hpw : power R X w = fun _ => r₀ := by
          funext x
          have hne : (fun t : X → R => t x) ≠ e := by
            intro hEq
            obtain ⟨t, ht⟩ := hno x
            exact ht (congrFun hEq t).symm
          simp [power, w, hne]
        have h1 : e (power R X w) = r₁ := by
          rw [he w]
          simp [w]
        rw [hpw, hconst] at h1
        exact hr h1
      obtain ⟨x, hx⟩ := hex
      refine ⟨x, hx, fun x' hx' => nontrivial_eq_of_forall_apply_eq (R := R) fun t => ?_⟩
      rw [← hx' t]
      exact hx t
    choose g hg huniq using hpt
    refine ⟨g, fun t => funext fun y => hg y t, fun g' hg' => funext fun y => ?_⟩
    exact huniq y (g' y) fun t => congrFun (hg' t) y
  · rintro ⟨g, hg, -⟩ w
    funext y
    rw [hg (power R X w)]
    change w (fun t => t (g y)) = w (fun t => f t y)
    congr 1
    funext t
    exact (congrFun (hg t) y).symm

private lemma reconstruction {R : Type u} [Nontrivial R] (A : Type u) (a : D R A → A)
    (ha : Laws a) :
    ∃ (X : Type u) (e : A ≃ (X → R)), Hom a (power R X) e ∧ Hom (power R X) a e.symm := by
  classical
  obtain ⟨r₀, -, -⟩ := exists_pair_ne R
  let X : Type u := {p : A → R // ∀ w : D R A, p (a w) = w p}
  have hagree : ∀ f₁ f₂ : D R A, (∀ p : X, f₁ p.val = f₂ p.val) → a f₁ = a f₂ := by
    intro f₁ f₂ hfg
    let p_of : (D R A → R) → (A → R) := fun F x => F (fun q => q x)
    let W : D R (D R A) := fun F =>
      if F = (fun w => w (p_of F)) then f₁ (p_of F) else f₂ (p_of F)
    have hL : (fun p : A → R => W (fun w => p (a w))) = f₂ := by
      funext p
      have hpof : p_of (fun w => p (a w)) = p := by
        funext x
        simp [p_of, ha.1 x]
      simp only [W, hpof]
      split_ifs with hEq
      · exact hfg ⟨p, fun w => congrFun hEq w⟩
      · rfl
    have hR : (fun p : A → R => W (fun w => w p)) = f₁ := by
      funext p
      have hpof : p_of (fun w => w p) = p := rfl
      simp [W, hpof]
    have h2 := ha.2 W
    rw [hL, hR] at h2
    exact h2.symm
  let ev : A → (X → R) := fun x p => p.val x
  have hev_inj : Injective ev := by
    intro x₁ x₂ h
    have h1 := hagree (fun p => p x₁) (fun p => p x₂) (fun p => congrFun h p)
    simpa [ha.1] using h1
  have hev_surj : Surjective ev := by
    intro g
    let f : D R A := fun p =>
      if hp : ∀ w : D R A, p (a w) = w p then g ⟨p, hp⟩ else r₀
    refine ⟨a f, funext fun p => ?_⟩
    show p.val (a f) = g p
    rw [p.prop f]
    simp [f, p.prop]
  let e : A ≃ (X → R) := Equiv.ofBijective ev ⟨hev_inj, hev_surj⟩
  have hhom : Hom a (power R X) e := by
    intro w
    funext p
    exact p.prop w
  have hhom_symm : Hom (power R X) a e.symm := by
    intro w
    apply e.injective
    rw [e.apply_symm_apply, hhom]
    congr 1
    funext q
    congr 1
    funext y
    exact congrArg q (e.apply_symm_apply y).symm
  exact ⟨X, e, hhom, hhom_symm⟩

private lemma gluing (R : Type u) [Nontrivial R] : Gluing R := by
  intro I U V l r Y b hb hcompat
  have hg_ex : ∀ i, ∃! g : Y → U i, ∀ f, b i f = f ∘ g := fun i => (pmap_iff (b i)).mp (hb i)
  choose g hg hguniq using hg_ex
  have hmatch : ∀ y i j, l i j (g i y) = r i j (g j y) := by
    intro y i j
    apply nontrivial_eq_of_forall_apply_eq (R := R)
    intro f
    have h1 := congrFun (hcompat i j f) y
    rw [hg i (f ∘ l i j), hg j (f ∘ r i j)] at h1
    exact h1
  let gm : Y → Matching U V l r := fun y => ⟨fun i => g i y, hmatch y⟩
  refine ⟨fun h => h ∘ gm, ⟨(pmap_iff _).mpr ⟨gm, fun _ => rfl, fun g' hg' => ?_⟩, ?_⟩, ?_⟩
  · exact funext fun y => nontrivial_eq_of_forall_apply_eq (R := R) fun h =>
      (congrFun (hg' h) y).symm
  · intro i f
    rw [hg i f]
    rfl
  · rintro c' ⟨hc'p, hc'eq⟩
    obtain ⟨g', hg', -⟩ := (pmap_iff c').mp hc'p
    have hg'_eq : g' = gm := by
      funext y
      apply Subtype.ext
      funext i
      apply nontrivial_eq_of_forall_apply_eq (R := R)
      intro f
      have h1 := congrFun (hc'eq i f) y
      rw [hg' (fun x => f (x.val i)), hg i f] at h1
      exact h1
    funext h
    rw [hg' h, hg'_eq]

private lemma extra_arrow : ExtraArrow := by
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  refine ⟨fun S => S ∈ U, Filter.univ_mem, U.empty_notMem, fun S T => ?_, ?_⟩
  · refine ⟨Filter.inter_mem_iff, U.union_mem_iff, ?_⟩
    change Sᶜ ∪ T ∈ U ↔ S ∈ U → T ∈ U
    rw [U.union_mem_iff, U.compl_mem_iff_notMem, imp_iff_not_or]
  · rintro ⟨n, hn⟩
    have hmem : ({n} : Set ℕ) ∈ U := (hn {n}).mpr rfl
    have hcof : ({n} : Set ℕ)ᶜ ∈ Filter.cofinite := by
      simp [Filter.mem_cofinite]
    have hcmem : ({n} : Set ℕ)ᶜ ∈ U := Ultrafilter.of_le Filter.cofinite hcof
    exact U.compl_notMem_iff.mpr hmem hcmem

end OMA.P_mo_351720

theorem OMA.solution : type_of% @OMA.S_mo_351720.main :=
  ⟨fun R _ => ⟨OMA.P_mo_351720.laws_power R, OMA.P_mo_351720.reconstruction,
    fun _ _ => OMA.P_mo_351720.pmap_iff, OMA.P_mo_351720.gluing R⟩,
   OMA.P_mo_351720.extra_arrow⟩
