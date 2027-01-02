import OMAStatements.S_mo_271115

-- Assembled & deduplicated from closed R2 tree of mo-271115 (PR lane)
-- Exact dedup: 22 identical Gap.* decls removed from H2 (reuses H1)

-- === R2 (reductions/mo-271115.R2.lean) ===
section OMAWrap_R2
-- Credit: @vavo
/-!
The column shifts control the row sizes by a collection of inequalities.
Only these sizes enter the packing lemma. It translates arbitrary row subsets
of the given sizes to disjoint sets. The diameter estimate is independent.
-/

namespace OMA.R_mo_271115_R2
open OMA.S_mo_271115 Finset

/-- Choose the vertical shifts to meet the row load bounds. -/
def H1 : Prop :=
  ∀ n : ℕ, 34 < n → n ≠ 37 → ∀ [NeZero n], ∀ S : Finset (Cell n), S.card = n →
    ∃ v : Shifts n,
    let A := S.image fun p => (p.2, p.1 + v p.2)
    let f := fun x : Fin n => (univ.filter fun j : Fin n => (j,x) ∈ A).card
    (∑ x, f x) = n ∧
    let B := ∑ x, if 3 ≤ f x then f x else 0
    let p : ℕ := ∑ x, if f x = 2 then 1 else 0
    let U : ℕ := ∑ x, if f x = 5 ∨ f x = 8 ∨ f x = 9 then 1 else 0
    let T : ℕ := ∑ x, if 4 ≤ f x ∧ f x ≤ 9 then 1 else 0
    let w := ∑ x, if f x ≤ 1 then 0 else
      4*f x-2+(if 6 ≤ f x then 1 else 0)+(if 10 ≤ f x then 1 else 0)
    3*(B+2*p) < 2*n ∧ 2*(B+p) < n ∧ 250*w < 500*n+17*p ∧
    50*B+56*p+100*w+50*U < 225*n ∧ 10*B+11*p+10*w+10*T < 25*n ∧
    2*B+2*p+3*w+T+2*U < 7*n ∧
    (∑ x, if f x ≤ 2 then 0 else if f x < 6 then 21*(f x-1) else 18*f x) < 6*n ∧
    ∀ k ≥ 4, (∑ x, if k ≤ f x then k*f x-(if f x=k then 2 else 0) else 0) < n

/-- Pack the rows by translations in the cyclic group. -/
def H2 : Prop :=
  ∀ n : ℕ, 34 < n → n ≠ 37 → ∀ [NeZero n], ∀ R : Fin n → Finset (Fin n),
    let f := fun x => (R x).card
    (∑ x, f x) = n →
    (let B := ∑ x, if 3 ≤ f x then f x else 0
    let p : ℕ := ∑ x, if f x = 2 then 1 else 0
    let U : ℕ := ∑ x, if f x = 5 ∨ f x = 8 ∨ f x = 9 then 1 else 0
    let T : ℕ := ∑ x, if 4 ≤ f x ∧ f x ≤ 9 then 1 else 0
    let w := ∑ x, if f x ≤ 1 then 0 else
      4*f x-2+(if 6 ≤ f x then 1 else 0)+(if 10 ≤ f x then 1 else 0)
    3*(B+2*p) < 2*n ∧ 2*(B+p) < n ∧ 250*w < 500*n+17*p ∧
    50*B+56*p+100*w+50*U < 225*n ∧ 10*B+11*p+10*w+10*T < 25*n ∧
    2*B+2*p+3*w+T+2*U < 7*n ∧
    (∑ x, if f x ≤ 2 then 0 else if f x < 6 then 21*(f x-1) else 18*f x) < 6*n ∧
    ∀ k ≥ 4, (∑ x, if k ≤ f x then k*f x-(if f x=k then 2 else 0) else 0) < n) →
    ∃ w : Shifts n, ∀ i ∈ (univ : Finset (Fin n)), ∀ j ∈ (univ : Finset (Fin n)),
      i ≠ j → Disjoint ((R i).image fun x => x-w i) ((R j).image fun x => x-w j)

/-- Route the balanced colourings. -/
def H3 : Prop :=
  ∀ n : ℕ, 34 < n → n ≠ 37 →
    diameterAtMost n (if n % 2 = 0 then 6*n-3 else 6*n+3)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_271115.main := by
  intro vertical pack diameter n hn ne
  letI : NeZero n := ⟨by omega⟩
  refine ⟨?_,diameter n hn ne⟩
  intro S sz
  obtain ⟨v,total,bounds⟩ := vertical n hn ne S sz
  let r (p : Cell n) := p.1 + v p.2
  let A := S.image fun p => (p.2, r p)
  let R (i : Fin n) := univ.filter fun j : Fin n => (j,i) ∈ A
  obtain ⟨w,ok⟩ := pack n hn ne R total bounds
  let f (p : Cell n) := p.2 - w (r p)
  have pos (x : Cell n) (hx : x ∈ S) :
      f x ∈ (R (r x)).image (fun j => j-w (r x)) :=
    mem_image.mpr ⟨x.2,mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨x,hx,rfl⟩⟩,rfl⟩
  have inj : Set.InjOn f (↑S) := by
    intro x hx y hy e
    by_cases eq : r x = r y
    · unfold f at e
      rw [eq] at e
      have h := sub_left_inj.mp e
      unfold r at eq
      rw [h] at eq
      exact Prod.ext (add_right_cancel eq) h
    exact (disjoint_left.mp (ok _ (mem_univ _) _ (mem_univ _) eq) (pos x hx)
      (e.symm ▸ pos y hy)).elim
  have full : S.image f = univ := eq_univ_of_card (S.image f) (by
    rw [card_image_iff.mpr inj,sz,Fintype.card_fin])
  refine ⟨v,fun i => -w i,?_⟩
  intro j
  change ∃! p, p ∈ S ∧ p.2 + -w (r p) = j
  simp only [← sub_eq_add_neg]
  obtain ⟨p,hp,e⟩ := mem_image.mp (show j ∈ S.image f from full.symm ▸ mem_univ j)
  exact ⟨p, ⟨hp,e⟩,fun q hq => inj hq.1 hp (hq.2.trans e.symm)⟩

end OMA.R_mo_271115_R2

end OMAWrap_R2

-- === H1 (proofs/mo-271115.R2.H1.lean) ===
section OMAWrap_H1

-- Credit: @vavo
open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def shift (H : Finset G) (a : G) := H.image (fun x => x-a)

@[simp] lemma shift_size (H : Finset G) (a : G) : (shift H a).card = H.card :=
  card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)

@[simp] lemma shift_mem (H : Finset G) (a x : G) : x ∈ shift H a ↔ x+a ∈ H := by
  simp [shift, sub_eq_iff_eq_add]

variable [Fintype G]

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def hit (S H : Finset G) (d : G) := S.filter fun x => x+d ∈ H
lemma hit_le (S H : Finset G) (d : G) : (hit S H d).card ≤ S.card :=
  card_filter_le _ _

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma total_hits (S H : Finset G) :
    ∑ d : G, (hit S H d).card = S.card * H.card := by
  simp only [hit, card_filter]
  rw [sum_comm]
  have aux (x : G) : ∑ d : G, (if x+d ∈ H then 1 else 0 : ℕ) = H.card := by
    have h := Equiv.sum_comp (Equiv.addLeft x) (fun z => (if z ∈ H then 1 else 0 : ℕ))
    refine h.trans ?_
    simp
  simp [aux]

variable {I : Type*} [Fintype I] [DecidableEq I]

end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

def loadAt (A : Finset I) (V : I → Finset G) (x : G) := (A.filter fun i => x ∈ V i).card
def pairsAt (A : Finset I) (V : I → Finset G) := ∑ x, loadAt A V x * (loadAt A V x - 1)

omit [AddCommGroup G] [DecidableEq I] in
lemma atotal (A : Finset I) (V : I → Finset G) :
    ∑ x, loadAt A V x = ∑ i ∈ A, (V i).card := by
  simp only [loadAt,card_filter]
  rw [sum_comm]
  simp

omit [AddCommGroup G] in
lemma grow (A : Finset I) (V : I → Finset G) (i : I) (hi : i ∉ A) :
    pairsAt (insert i A) V = pairsAt A V + 2 * ∑ x ∈ V i, loadAt A V x := by
  have e (x : G) : loadAt (insert i A) V x = loadAt A V x + if x ∈ V i then 1 else 0 := by
    simp only [loadAt,filter_insert]
    split
    · rw [card_insert_of_notMem (fun h => hi (mem_filter.mp h).1)]
    · simp
  have h (x : G) : loadAt (insert i A) V x * (loadAt (insert i A) V x - 1) =
      loadAt A V x * (loadAt A V x - 1) + 2 * (if x ∈ V i then loadAt A V x else 0) := by
    rw [e]
    split
    · cases loadAt A V x <;> simp; ring
    · simp
  unfold pairsAt
  simp_rw [h]
  rw [sum_add_distrib,←mul_sum,←sum_filter]
  simp
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem anchor_count (S H : Finset G) (f : G → ℕ) :
    ∑ x ∈ S, ∑ y ∈ H, f (y-x) = ∑ d, (hit S H d).card * f d := by
  have aux (x : G) : ∑ d, (if x+d ∈ H then f d else 0) = ∑ y ∈ H, f (y-x) := by
    have e := Equiv.sum_comp (Equiv.addLeft x) (fun y => if y ∈ H then f (y-x) else 0)
    simpa [← sum_filter] using e
  simp only [hit,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm (s:=univ)]
  exact sum_congr rfl fun x _ => (aux x).symm

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem corr429 (S T : Finset G) (d : G) :
    ∑ x, (hit S T x).card * (hit S T (x+d)).card =
    ∑ y, (hit S S y).card * (hit T T (y+d)).card := by
  rw [← anchor_count S T (fun x => (hit S T (x+d)).card),
    ← anchor_count S S (fun y => (hit T T (y+d)).card)]
  refine sum_congr rfl fun s _ => ?_
  simp only [hit,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => ?_
  rw [show u+(t-s+d)=t+(u-s+d) by abel]

end Gap

open Finset
namespace Gap
variable {ι G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem square592 (A : Finset ι) (z : ι → ℝ) (a m : ℝ)
    (lo : ∀ i ∈ A, 0 ≤ z i) (hi : ∀ i ∈ A, z i ≤ a)
    (hm : 0 ≤ m) (small : m ≤ ∑ i ∈ A, z i) :
    (∑ i ∈ A, z i ^ 2) + m*a ≤ (a+m) * ∑ i ∈ A, z i := by
  by_cases h : (∑ i ∈ A, z i) ≤ a
  · have aux : ∑ i ∈ A, z i ^ 2 ≤ (∑ i ∈ A, z i) * ∑ i ∈ A, z i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi'
      rw [sq]
      exact mul_le_mul_of_nonneg_right (single_le_sum lo hi') (lo i hi')
    nlinarith only [aux, mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr h)]
  have aux : ∑ i ∈ A, z i ^ 2 ≤ a * ∑ i ∈ A, z i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi' => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hi i hi') (lo i hi')
  linarith only [aux, mul_le_mul_of_nonneg_left (le_of_not_ge h) hm]

theorem greedy592 (T : Finset G) (A : Finset ι) (V : ι → Finset G)
    (a S N : ℝ) (ha : (T.card:ℝ) = a)
    (hs : ∑ i ∈ A, ((V i).card:ℝ) = S) (hn : (Fintype.card G:ℝ) = N) :
    ∃ t : G, (N-S)*a*(∑ i ∈ A, ((hit T (V i) t).card:ℝ)) +
        (∑ i ∈ A, ∑ d, ((hit T (V i) d).card:ℝ)^2) ≤ a^2*S := by
  let z := fun d i => ((hit T (V i) d).card:ℝ)
  let Z := fun d => ∑ i ∈ A, z d i
  obtain ⟨t,_,least⟩ := exists_min_image univ Z univ_nonempty
  have pos (d) (i) (_ : i ∈ A) : 0 ≤ z d i := Nat.cast_nonneg _
  have top (d) (i) (_ : i ∈ A) : z d i ≤ a := by
    unfold z
    rw [← ha]
    exact_mod_cast hit_le T (V i) d
  have avg : ∑ d, Z d = a*S := by
    unfold Z z
    rw [sum_comm]
    simp only [← Nat.cast_sum, total_hits, Nat.cast_mul, ha]
    rw [← mul_sum, hs]
  have low : 0 ≤ Z t := sum_nonneg (pos t)
  have bd := sum_le_sum (s:=univ) (fun d hd =>
    square592 A (z d) a (Z t) (pos d) (top d) low (least d hd))
  change (∑ d, ((∑ i ∈ A, (z d i)^2) + Z t*a)) ≤ ∑ d, (a+Z t)*Z d at bd
  rw [sum_add_distrib, sum_comm, sum_const, card_univ, nsmul_eq_mul, hn,
    ← mul_sum, avg] at bd
  refine ⟨t, ?_⟩
  change (N-S)*a*Z t + (∑ i ∈ A, ∑ d, (z d i)^2) ≤ a^2*S
  linarith only [bd]
end Gap

namespace Gap

noncomputable def den593 (x : ℝ) : ℝ := 1+x+x^2/2

theorem step593 (y p j a b c : ℝ)
    (hy : 0 ≤ y) (hp : 0 ≤ p) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (top : b ≤ den593 y) (next : a+p*b ≤ c) :
    (1-p)*((j+y)^2+y-2+a/den593 y) +
    p*((j+1+y)^2+y-2+b/den593 y) ≤
    (j+(y+p))^2+(y+p)-2+c/den593 (y+p) := by
  have dy : 0 < den593 y := by unfold den593; positivity
  have dz : 0 < den593 (y+p) := by unfold den593; positivity
  have den : (1-p)*den593 (y+p) ≤ den593 y := by
    unfold den593
    nlinarith [mul_nonneg hp (sq_nonneg y), mul_nonneg hy (sq_nonneg p),
      mul_nonneg hp (sq_nonneg p)]
  have fac : (1-p)*(a+p*b)/den593 y ≤ c/den593 (y+p) := by
    rw [div_le_div_iff₀ dy dz]
    linarith only [mul_le_mul_of_nonneg_right den (show 0 ≤ a+p*b by positivity),
      mul_le_mul_of_nonneg_right next dy.le]
  have drop := mul_le_mul_of_nonneg_left ((div_le_one dy).mpr top) (sq_nonneg p)
  simp only [div_eq_mul_inv] at fac drop ⊢
  linarith only [fac,drop]

end Gap

open Finset
namespace Gap

noncomputable def extra595 (y : ℝ) : ℕ → ℝ
  | 0 => 2+y+y^2/2
  | 1 => 1+y
  | 2 => 1
  | _ => 0

noncomputable def price595 (y : ℝ) (j : ℕ) :=
  ((j:ℝ)+y)^2+y-2+extra595 y j / den593 y

theorem add595 (y p : ℝ) (j : ℕ) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (1-p)*price595 y j + p*price595 y (j+1) ≤ price595 (y+p) j := by
  unfold price595
  rw [Nat.cast_add, Nat.cast_one]
  apply step593 _ _ _ _ _ _ hy hp
  · rcases j with _|_|_|j <;> simp only [extra595] <;> positivity
  · rcases j with _|_|j <;> simp only [extra595] <;> positivity
  · rcases j with _|_|j <;> simp only [extra595, den593] <;> nlinarith
  · rcases j with _|_|_|j <;> simp only [extra595] <;> nlinarith

variable {G I : Type*} [AddCommGroup G] [Fintype G]

end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

theorem place596 (T : Finset G) (f : G → ℕ) (N y p : ℝ)
    (hn : (Fintype.card G:ℝ) = N) (hy : 0 ≤ y) (hp : 0 ≤ p)
    (mass : (T.card:ℝ) = N*p) :
    ∃ t : G, (∑ x, price595 y (f x + if x+t ∈ T then 1 else 0)) ≤
      ∑ x, price595 (y+p) (f x) := by
  have np : 0 < N := by rw [← hn]; positivity
  let L := fun t => ∑ x, price595 y (f x + if x+t ∈ T then 1 else 0)
  obtain ⟨t,_,least⟩ := exists_min_image univ L univ_nonempty
  have avg (x : G) (_ : x ∈ univ) :
      ∑ t, price595 y (f x + if x+t ∈ T then 1 else 0) ≤
        N * price595 (y+p) (f x) := by
    let a := price595 y (f x)
    let b := price595 y (f x+1)
    have h (t : G) : price595 y (f x + if x+t ∈ T then 1 else 0) =
        a + if x+t ∈ T then b-a else 0 := by
      split <;> simp [a,b]
    have count := Equiv.sum_comp (Equiv.addLeft x) (fun d => if d ∈ T then b-a else 0)
    simp only [Equiv.coe_addLeft] at count
    simp_rw [h]
    rw [sum_add_distrib]
    refine le_trans (le_of_eq (congrArg (fun z : ℝ => (∑ _ : G, a) + z) count)) ?_
    simp only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, card_univ, nsmul_eq_mul, hn, mass]
    unfold a b
    linarith only [mul_le_mul_of_nonneg_left (add595 y p (f x) hy hp) np.le]
  have low := sum_le_sum least
  have high := sum_le_sum avg
  rw [sum_const,card_univ,nsmul_eq_mul,hn] at low
  rw [sum_comm,← mul_sum] at high
  exact ⟨t, le_of_mul_le_mul_left (low.trans high) np⟩

theorem finish596 (A : Finset I) (V : I → Finset G) (p : I → ℝ)
    (f : G → ℕ) (N : ℝ) (hn : (Fintype.card G:ℝ) = N)
    (hp : ∀ i, 0 ≤ p i) (mass : ∀ i, ((V i).card:ℝ) = N*p i) :
    ∃ t : I → G, (∑ x, price595 0 (f x + ∑ i ∈ A, if x+t i ∈ V i then 1 else 0)) ≤
      ∑ x, price595 (∑ i ∈ A, p i) (f x) := by
  induction A using Finset.induction_on generalizing f with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert i A hi ih =>
    rw [sum_insert hi]
    have rem := sum_nonneg (s:=A) fun j _ => hp j
    obtain ⟨d,hd⟩ := place596 (V i) f N _ _ hn rem (hp i) (mass i)
    obtain ⟨u,hu⟩ := ih (fun x => f x + if x+d ∈ V i then 1 else 0)
    refine ⟨Function.update u i d, ?_⟩
    rw [add_comm (p i)]
    refine le_trans ?_ (hu.trans hd)
    apply le_of_eq
    refine sum_congr rfl fun x _ => ?_
    rw [sum_insert hi, Function.update_self, ← add_assoc]
    have same : (∑ j ∈ A, if x+Function.update u i d j ∈ V j then 1 else 0) =
        ∑ j ∈ A, if x+u j ∈ V j then 1 else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    rw [same]
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

omit [Fintype G] [DecidableEq I] in
theorem insert599 (A : Finset I) (V : I → Finset G) (T : Finset G) (t : G) :
    (∑ x ∈ shift T (-t), loadAt A V x) = ∑ i ∈ A, (hit T (V i) t).card := by
  have move : (∑ x ∈ shift T (-t), loadAt A V x) =
      ∑ x ∈ T, loadAt A V (x- -t) := sum_image (fun _ _ _ _ h => sub_left_inj.mp h)
  rw [move]
  simp only [sub_neg_eq_add, loadAt, card_filter, hit]
  rw [sum_comm]

omit [DecidableEq I] in
theorem adjust599 (T H : Finset G) (d : G) :
    (∑ t, ((hit T (shift H d) t).card:ℝ)^2) =
      ∑ t, ((hit T H t).card:ℝ)^2 := by
  have same (t : G) : hit T (shift H d) t = hit T H (t+d) := by
    ext x
    simp only [hit, mem_filter, shift_mem, add_assoc]
  simp_rw [same]
  exact Equiv.sum_comp (Equiv.addRight d) fun t => ((hit T H t).card:ℝ)^2

end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

omit [AddCommGroup G] [DecidableEq I] in
theorem convert601 (A : Finset I) (U : I → Finset G) :
    (pairsAt A U:ℝ) = ∑ x, (loadAt A U x:ℝ)*((loadAt A U x:ℝ)-1) := by
  rw [pairsAt, Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  cases loadAt A U x <;> simp

end Gap

namespace Gap

noncomputable def den609 (s : ℝ) := 1-s+s^2/5
noncomputable def g609 (s : ℝ) := 1/2-s*(2-s)/(12*den609 s)
noncomputable def f609 (s : ℝ) := g609 s/(1-s)
noncomputable def m609 (s : ℝ) := (2-2*s+3*s^2/5)/(12*(den609 s)^2)

theorem pos609 (s : ℝ) (h : s < 1) : 0 < den609 s := by
  unfold den609
  nlinarith [sq_nonneg s]

theorem coeff609 (s : ℝ) (lo : 0 ≤ s) (h : s < 1) :
    1 ≤ 2*g609 s + s*(f609 s-m609 s) := by
  have d := pos609 s h
  have v : 0 < 1-s := by linarith
  have eq : 2*g609 s+s*(f609 s-m609 s)-1 =
      s^5/(300*(den609 s)^2*(1-s)) := by
    unfold f609 g609 m609
    field_simp
    unfold den609
    ring
  exact sub_nonneg.mp (eq.symm ▸ (by positivity : 0 ≤ s^5/(300*(den609 s)^2*(1-s))))

theorem slope609 (s t : ℝ) (lo : 0 ≤ t) (h : t ≤ s) (top : s < 1) :
    g609 s ≤ g609 t ∧ g609 t ≤ g609 s + (s-t)*m609 s := by
  have a := pos609 s top
  have b := pos609 t (h.trans_lt top)
  have ss := lo.trans h
  have p := sub_nonneg.mpr h
  have diff : g609 t - g609 s =
      (s-t)*(2-s-t+3*s*t/5)/(12*den609 s*den609 t) := by
    unfold g609
    field_simp
    unfold den609
    ring
  have nz : 0 ≤ 2-s-t+3*s*t/5 := by nlinarith
  constructor
  · rw [← sub_nonneg, diff]
    positivity
  have rem : g609 s + (s-t)*m609 s - g609 t =
      (s-t)^2*(1-4*s/5+s^2/5-t*(2-2*s+3*s^2/5)/5)/(12*(den609 s)^2*den609 t) := by
    unfold g609 m609
    field_simp
    unfold den609
    ring
  have mp : 0 ≤ 2-2*s+3*s^2/5 := by nlinarith [sq_nonneg s]
  have pay : 0 ≤ 1-4*s/5+s^2/5-t*(2-2*s+3*s^2/5)/5 := by
    linarith [mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith) mp, sq_nonneg s]
  rw [← sub_nonneg,rem]
  positivity

theorem slot609 (s t D E : ℝ) (lo : 0 ≤ t) (h : t ≤ s) (top : s < 1)
    (ed : E ≤ D) (nn : 0 ≤ E) :
    g609 s*(D-E) + (s-t)*(f609 s-m609 s)*D ≤
      (1-t)*(f609 s*D-f609 t*E) := by
  obtain ⟨le,tan⟩ := slope609 s t lo h top
  have eq (x : ℝ) (hx : x < 1) : (1-x)*f609 x = g609 x := by
    unfold f609
    have xp : 0 < 1-x := by linarith
    field_simp
  have dn := nn.trans ed
  linarith only [mul_le_mul_of_nonneg_right le (sub_nonneg.mpr ed),
    mul_le_mul_of_nonneg_right tan dn,
    congrArg (fun z : ℝ => z*D) (eq s top),congrArg (fun z : ℝ => z*E) (eq t (h.trans_lt top))]
end Gap

open Finset
namespace Gap
variable {I : Type*} [DecidableEq I]

noncomputable def debt610 (A : Finset I) (d : I → I → ℝ) :=
  ∑ i ∈ A, ∑ j ∈ A, d i j

theorem cost610 (A : Finset I) (d : I → I → ℝ) (diag : ∀ i, d i i = 0)
    (i : I) (hi : i ∈ A) :
    debt610 A d - debt610 (A.erase i) d =
      (∑ j ∈ A, d i j) + ∑ j ∈ A, d j i := by
  have col (j : I) : (∑ k ∈ A, d j k) = d j i + ∑ k ∈ A.erase i, d j k :=
    (add_sum_erase A (d j) hi).symm
  have e := add_sum_erase A (fun j => ∑ k ∈ A, d j k) hi
  have aux : ∑ j ∈ A.erase i, ∑ k ∈ A, d j k =
      (∑ j ∈ A.erase i, d j i) + debt610 (A.erase i) d := by
    simp_rw [col]
    rw [sum_add_distrib]
    rfl
  rw [aux] at e
  have c := add_sum_erase A (fun j => d j i) hi
  rw [diag] at c
  unfold debt610 at *
  linarith

theorem choose610 (A : Finset I) (p : I → ℝ) (d : I → I → ℝ) (s : ℝ)
    (live : A.Nonempty) (pos : ∀ i, 0 ≤ p i) (nn : ∀ i j, 0 ≤ d i j)
    (diag : ∀ i, d i i = 0) (sum : ∑ i ∈ A, p i = s) (cap : s < 1) :
    ∃ i ∈ A, (∑ j ∈ A, d i j) ≤ (1-(∑ j ∈ A.erase i, p j)) *
      (f609 s*debt610 A d - f609 (∑ j ∈ A.erase i, p j)*debt610 (A.erase i) d) := by
  let D := debt610 A d
  let h := (f609 s-m609 s)*D
  have dn (B : Finset I) : 0 ≤ debt610 B d :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => nn i j
  have lhs : (∑ i ∈ A, (g609 s*((∑ j ∈ A, d i j) + ∑ j ∈ A, d j i) + p i*h)) =
      (2*g609 s + s*(f609 s-m609 s))*D := by
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← sum_mul, sum,
      sum_comm (f:=fun i j => d j i)]
    unfold h D debt610
    ring
  by_contra! contra
  have lower (i) (hi : i ∈ A) :
      g609 s*((∑ j ∈ A, d i j) + ∑ j ∈ A, d j i) + p i*h < ∑ j ∈ A, d i j := by
    have eq := add_sum_erase A p hi
    rw [sum] at eq
    have low : (∑ j ∈ A.erase i, p j) ≤ s := by linarith [pos i]
    have save := cost610 A d diag i hi
    have sub : debt610 (A.erase i) d ≤ debt610 A d := by
      rw [← sub_nonneg,save]
      exact add_nonneg (sum_nonneg fun j _ => nn i j) (sum_nonneg fun j _ => nn j i)
    have z := slot609 _ _ _ _ (sum_nonneg (s:=A.erase i) fun j _ => pos j) low cap sub (dn _)
    rw [save, show s-(∑ j ∈ A.erase i, p j) = p i by linarith, mul_assoc (p i)] at z
    exact z.trans_lt (contra i hi)
  have both := sum_lt_sum_of_nonempty live lower
  rw [lhs] at both
  have sp : 0 ≤ s := sum ▸ sum_nonneg fun j _ => pos j
  have ok := mul_le_mul_of_nonneg_right (coeff609 s sp cap) (dn A)
  rw [one_mul] at ok
  exact (not_lt.mpr ok) both
end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I] [DecidableEq I]
noncomputable def quad670 (w : I → I → ℝ) (x : I → ℝ) :=
  ∑ i, ∑ j, w i j * x i * x j
noncomputable def grad670 (w : I → I → ℝ) (x : I → ℝ) (i : I) :=
  ∑ j, (w i j + w j i) * x j
noncomputable def step670 (x : I → ℝ) (i : I) (t : ℝ) (j : I) :=
  x j + if j=i then t else 0

theorem mass670 (x : I → ℝ) (i : I) (t : ℝ) :
    ∑ j, step670 x i t j = (∑ j, x j) + t := by
  simp [step670,sum_add_distrib]

theorem move670 (w : I → I → ℝ) (x : I → ℝ) (i : I) (t : ℝ) (diag : w i i = 0) :
    quad670 w (step670 x i t) = quad670 w x + t * grad670 w x i := by
  have row (j : I) : ∑ l, w j l * step670 x i t j * step670 x i t l =
      (∑ l, w j l * x j * x l) + t * (w j i * x j) +
      (if j=i then t * ∑ l, w i l * x l else 0) := by
    by_cases h : j=i
    · subst j
      simp only [step670, if_true, mul_add, add_mul, sum_add_distrib,
        mul_ite, mul_zero, sum_ite_eq', mem_univ, diag, zero_mul, add_zero]
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intros
      ring
    simp [step670,h,mul_add,sum_add_distrib,mul_ite]
    ring
  unfold quad670 grad670
  simp_rw [row]
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true,add_mul]
  ring

theorem swap670 (w : I → I → ℝ) (x : I → ℝ) (i j : I) (t : ℝ)
    (diag : ∀ a, w a a = 0) (nn : ∀ a b, 0 ≤ w a b)
    (order : grad670 w x i ≤ grad670 w x j) (pos : 0 ≤ t) :
    quad670 w (step670 (step670 x i t) j (-t)) ≤ quad670 w x := by
  have h : grad670 w (step670 x i t) j = grad670 w x j + (w j i+w i j)*t := by
    simp [grad670,step670,mul_add,sum_add_distrib,mul_ite]
  rw [move670 _ _ _ _ (diag j),move670 _ _ _ _ (diag i),h]
  linarith only [mul_le_mul_of_nonneg_left order pos,
    mul_nonneg (add_nonneg (nn j i) (nn i j)) (sq_nonneg t)]
end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I]

theorem half673 (x y p q t c : ℝ) (hp : x^2=t*p) (hq : y^2=t*q)
    (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) :
    2*t*(p*q*c) ≤ c*q*x*y+c*p*y*x := by
  apply le_of_mul_le_mul_left _ ht
  have aux : c*(x*y)*(x-y)^2 ≥ 0 := mul_nonneg (mul_nonneg hc (mul_nonneg hx hy)) (sq_nonneg _)
  have eql : (t*p)*(t*q) = x^2*y^2 := by rw [hp,hq]
  linarith only [aux,congrArg (fun z => z*c) eql,congrArg (fun z => z*(x*y*c)) hp,
    congrArg (fun z => z*(x*y*c)) hq]

end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I]

theorem mixed797 (p q y t c : ℝ) (hp : 1 ≤ t*p) (hq : y^2=t*q) (ht : 0 < t)
    (hy : 0 ≤ y) (top : y ≤ 1) (cn : 0 ≤ c) (upper : c ≤ q) :
    2*t*(p*q*c) ≤ c*q*y+c*p*y + p*q*((t*p-1)*y) := by
  have pq : q ≤ p*y := by
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [hq,mul_le_of_le_one_left hy top,mul_le_mul_of_nonneg_right hp hy]
  have sub : 2*t*p*q ≤ q*y+p*y+q*(t*p-1) := by
    linarith only [mul_nonneg (sub_nonneg.mpr top) (sub_nonneg.mpr pq),
      congrArg (fun z => p*z) hq]
  have qn := cn.trans upper
  linarith only [mul_le_mul_of_nonneg_right sub cn,
    mul_le_mul_of_nonneg_left (upper.trans pq) (mul_nonneg qn (sub_nonneg.mpr hp))]

theorem pair797 (x y p q t c : ℝ) (xp : x^2=t*p ∨ x=1 ∧ 1 ≤ t*p)
    (yq : y^2=t*q ∨ y=1 ∧ 1 ≤ t*q)
    (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) (ux : x ≤ 1) (uy : y ≤ 1)
    (cn : 0 ≤ c) (cp : c ≤ p) (cq : c ≤ q) :
    2*t*(p*q*c) ≤ c*q*x*y+c*p*y*x + p*q*((t*p-x^2)*y+(t*q-y^2)*x) := by
  rcases xp with hp|⟨rfl,hp⟩ <;> rcases yq with hq|⟨rfl,hq⟩
  · rw [hp,hq]
    simpa using half673 x y p q t c hp hq ht hx hy cn
  · rw [hp]
    linarith only [mixed797 q p x t c hq hp ht hx ux cn cp]
  · rw [hq]
    linarith only [mixed797 p q y t c hp hq ht hy uy cn cq]
  · linarith only [mul_le_mul_of_nonneg_left cp (mul_nonneg (cn.trans cq) (sub_nonneg.mpr hp)),
      mul_le_mul_of_nonneg_left cq (mul_nonneg (cn.trans cp) (sub_nonneg.mpr hq))]

set_option maxHeartbeats 600000 in
theorem save797 (C w : I → I → ℝ) (p x : I → ℝ) (t : ℝ)
    (sym : ∀ i j, C i j=C j i) (cn : ∀ i j, 0 ≤ C i j) (cp : ∀ i j, C i j ≤ p i)
    (wp : ∀ i j, w i j * p i * p j = p i*p j-C i j*p j)
    (ht : 0 < t) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (cl : ∀ i, x i^2=t*p i ∨ x i=1 ∧ 1 ≤ t*p i) :
    quad670 w (fun i => p i*x i) + t*(∑ i, ∑ j, p i*p j*C i j) ≤ (∑ i, p i*x i)^2 +
      (∑ i, p i*x i)*(∑ i, p i*(t*p i-x i^2)) := by
  let L := fun i j => w i j*(p i*x i)*(p j*x j)
  let d := fun i => p i*(t*p i-x i^2)
  have one (i j) : L i j + L j i + 2*t*(p i*p j*C i j) ≤ 2*(p i*x i)*(p j*x j) +
      (p i*x i)*d j + d i*(p j*x j) := by
    unfold L d
    have e := wp j i
    rw [sym j i] at e
    linarith only [pair797 _ _ _ _ _ _ (cl i) (cl j) ht (box i).1 (box j).1 (box i).2
      (box j).2 (cn i j) (cp i j) (by rw [sym];exact cp j i),
      congrArg (fun z => z*(x i*x j)) (wp i j),congrArg (fun z => z*(x i*x j)) e]
  have v := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => one i j))
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at v
  have c := sum_comm (s:=univ) (t:=univ) (f:=L)
  change (∑ i, ∑ j, L i j) + _ ≤ _ + _ * ∑ i, d i
  linarith only [v,c]
end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I]

theorem mass799 (p : I → ℝ) (s : ℝ) (hp : ∀ i, 0 < p i)
    (hs : 0 < s) (enough : s ≤ ∑ i,p i) :
    ∃ (t : ℝ) (x : I → ℝ), 0 < t ∧ (∑ i,p i*x i)=s ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i, x i^2=t*p i ∨ x i=1 ∧ 1 ≤ t*p i := by
  let T := ∑ i,(p i)⁻¹
  let f := fun t : ℝ => ∑ i,p i*min 1 (Real.sqrt (t*p i))
  have ct : Continuous f := by unfold f; fun_prop
  have zero : f 0 = 0 := by simp [f]
  have high : f T = ∑ i,p i := by
    refine sum_congr rfl fun i _ => ?_
    have h : (p i)⁻¹ ≤ T := single_le_sum (f:=fun i => (p i)⁻¹)
      (fun j _ => (inv_pos.mpr (hp j)).le) (mem_univ i)
    have ge : 1 ≤ T*p i := by
      simpa [(hp i).ne'] using mul_le_mul_of_nonneg_right h (hp i).le
    rw [min_eq_left (Real.one_le_sqrt.mpr ge),mul_one]
  have non : 0 ≤ T := sum_nonneg fun i _ => (inv_pos.mpr (hp i)).le
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc non ct.continuousOn
    (show s ∈ Set.Icc (f 0) (f T) by rw [zero,high]; exact ⟨hs.le,enough⟩)
  have pos : 0 < t := lt_of_le_of_ne ht.1 (by intro h; rw [← h,zero] at eq; exact hs.ne eq)
  refine ⟨t,fun i => min 1 (Real.sqrt (t*p i)),pos,eq,fun i =>
    ⟨le_min zero_le_one (Real.sqrt_nonneg _), min_le_left _ _⟩,fun i => ?_⟩
  rcases le_total 1 (Real.sqrt (t*p i)) with ge|le
  · exact Or.inr ⟨min_eq_left ge,Real.one_le_sqrt.mp ge⟩
  · left
    dsimp only
    rw [min_eq_right le,Real.sq_sqrt (mul_pos pos (hp i)).le]
end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem spread800 (p x : I → ℝ) (hp : ∀ i, 0 < p i) :
    (∑ i,p i*x i)^2 ≤ (∑ i,p i)*(∑ i,p i*x i^2) := by
  have v (i j : I) : 2*(p i*x i)*(p j*x j) ≤ p i*(p j*x j^2)+(p i*x i^2)*p j := by
    linarith only [mul_nonneg (mul_pos (hp i) (hp j)).le (sq_nonneg (x i-x j))]
  have z := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => v i j))
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at z
  linarith only [z]

end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 600000 in
theorem trim801 (w : I → I → ℝ) (p x : I → ℝ) (diag : ∀ a, w a a = 0)
    (nn : ∀ a b, 0 ≤ w a b) (box : ∀ i, 0 ≤ x i ∧ x i ≤ p i)
    (A : Finset I) (inside : ∀ i, 0 < x i → x i < p i → i ∈ A) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ p i) ∧ (∑ i, y i) = ∑ i, x i ∧
      quad670 w y ≤ quad670 w x ∧
      (∀ i, 0 < y i → y i < p i → i ∈ A) ∧
      ∀ i j, 0 < y i → y i < p i → 0 < y j → y j < p j → i=j := by
  induction A using Finset.strongInductionOn generalizing x with
  | _ A ih =>
    by_cases h : ∀ i j, 0 < x i → x i < p i → 0 < x j → x j < p j → i=j
    · exact ⟨x,box,rfl,le_rfl,inside,h⟩
    push Not at h
    obtain ⟨a,b,ha,ua,hb,ub,ne⟩ := h
    have ex : ∃ i j, 0 < x i ∧ x i < p i ∧ 0 < x j ∧ x j < p j ∧
        i≠j ∧ grad670 w x i ≤ grad670 w x j := by
      rcases le_total (grad670 w x a) (grad670 w x b) with h|h
      · exact ⟨a,b,ha,ua,hb,ub,ne,h⟩
      · exact ⟨b,a,hb,ub,ha,ua,ne.symm,h⟩
    obtain ⟨i,j,hi,ui,hj,uj,hij,order⟩ := ex
    let t := min (p i-x i) (x j)
    let z := step670 (step670 x i t) j (-t)
    have ht : 0 ≤ t := le_min (sub_nonneg.mpr ui.le) hj.le
    have zi : z i=x i+t := by simp [z,step670,hij]
    have zj : z j=x j-t := by simp [z,step670,hij.symm,sub_eq_add_neg]
    have same (k) (a : k≠i) (b : k≠j) : z k=x k := by simp [z,step670,a,b]
    have bounds (k) : 0 ≤ z k ∧ z k ≤ p k := by
      by_cases a : k=i
      · subst k
        rw [zi]
        constructor <;> linarith [show t ≤ p i-x i from min_le_left _ _]
      by_cases b : k=j
      · subst k
        rw [zj]
        constructor <;> linarith [show t ≤ x j from min_le_right _ _]
      rw [same k a b]
      exact box k
    have gone : ∃ k ∈ A, z k=0 ∨ z k=p k := by
      rcases le_total (p i-x i) (x j) with hh|hh
      · exact ⟨i,inside i hi ui,Or.inr (by rw [zi,show t=_ from min_eq_left hh];ring)⟩
      · exact ⟨j,inside j hj uj,Or.inl (by rw [zj,show t=_ from min_eq_right hh];ring)⟩
    obtain ⟨k,hk,hz⟩ := gone
    have sub (l) (lo : 0 < z l) (up : z l < p l) : l ∈ A.erase k := by
      apply mem_erase.mpr
      refine ⟨by intro eq; subst l; rcases hz with h|h <;> linarith,?_⟩
      by_cases a : l=i
      · exact a.symm ▸ inside i hi ui
      by_cases b : l=j
      · exact b.symm ▸ inside j hj uj
      rw [same l a b] at lo up
      exact inside l lo up
    obtain ⟨y,by',mass,cost,inc,endp⟩ := ih _ (erase_ssubset hk) z bounds sub
    rw [show (∑ l, z l) = ∑ l, x l by unfold z;rw [mass670,mass670];ring] at mass
    exact ⟨y,by',mass,cost.trans (swap670 w x i j t diag nn order ht),
      fun i u v => mem_of_mem_erase (inc i u v),endp⟩
end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem round802 (w : I → I → ℝ) (p x : I → ℝ) (diag : ∀ a, w a a = 0)
    (nn : ∀ a b, 0 ≤ w a b) (box : ∀ i, 0 ≤ x i ∧ x i ≤ p i)
    (h a b : ℝ) (hh : 0 ≤ h) (cap : ∀ i, 0 < x i → x i < p i → p i ≤ h) (ha : 0 ≤ a) :
    ∃ y : I → ℝ, (∀ i, y i=0 ∨ y i=p i) ∧ |(∑ i, y i)-(∑ i, x i)| ≤ h ∧
      quad670 w y - b*((∑ i,y i)-(∑ i,x i)) + a*((∑ i,y i)-(∑ i,x i))^2 ≤
        quad670 w x + a*h^2/4 := by
  let A := univ.filter (fun i => p i ≤ h)
  obtain ⟨z,bz,mz,qz,inc,uniq⟩ := trim801 w p x diag nn box A
    (fun i u v => mem_filter.mpr ⟨mem_univ _,cap i u v⟩)
  have pay := mul_nonneg ha (sq_nonneg h)
  by_cases all : ∀ i, z i=0 ∨ z i=p i
  · exact ⟨z,all,by simpa [mz] using hh,by rw [mz,sub_self];linarith⟩
  push Not at all
  obtain ⟨i,lo,hi⟩ := all
  have bi := bz i
  have ci := (mem_filter.mp (inc i (lt_of_le_of_ne bi.1 lo.symm) (lt_of_le_of_ne bi.2 hi))).2
  let L := grad670 w z i - b + a*(p i-2*z i)
  have ex : ∃ t, (t = -z i ∨ t = p i-z i) ∧ t*L ≤ 0 := by
    rcases le_total L 0 with l|l
    · exact ⟨p i-z i,Or.inr rfl,mul_nonpos_of_nonneg_of_nonpos (by linarith) l⟩
    · exact ⟨-z i,Or.inl rfl,mul_nonpos_of_nonpos_of_nonneg (by linarith) l⟩
  obtain ⟨t,ht,prod⟩ := ex
  refine ⟨step670 z i t,?_,?_,?_⟩
  · intro j
    by_cases h : j=i
    · subst j
      simp only [step670,if_true]
      rcases ht with e|e
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    simp only [step670,if_neg h,add_zero]
    by_contra! h'
    have bj := bz j
    exact h (uniq j i (by grind) (by grind) (by grind) (by grind))
  · rw [mass670,mz,add_sub_cancel_left,abs_le]
    rcases ht with h|h <;> constructor <;> linarith
  · rw [move670 _ _ _ _ (diag i),mass670,mz,add_sub_cancel_left]
    have aux := mul_le_mul_of_nonneg_left (show 4*z i*(p i-z i) ≤ h^2 by
      nlinarith [sq_nonneg (p i-2*z i)]) ha
    unfold L at prod
    rcases ht with e|e <;> rw [e] at prod ⊢ <;> linarith only [prod,qz,aux]
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

set_option maxHeartbeats 600000 in
theorem pack612 (A : Finset I) (V : I → Finset G) (p : I → ℝ)
    (N : ℝ) (hn : (Fintype.card G:ℝ) = N) (pos : ∀ i, 0 < p i)
    (mass : ∀ i, ((V i).card:ℝ) = N*p i)
    (d : I → I → ℝ) (nn : ∀ i j, 0 ≤ d i j) (diag : ∀ i, d i i = 0)
    (bound : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      ((V i).card:ℝ)^2*(V j).card ≤
        (∑ t, ((hit (V i) (V j) t).card:ℝ)^2) + N^3 * p i * d i j)
    (small : ∑ i ∈ A, p i < 1) :
    ∃ U : I → Finset G, (∀ i ∈ A, ∃ t, U i = shift (V i) t) ∧
      (pairsAt A U:ℝ) ≤ 2*N*(f609 (∑ i ∈ A, p i)*debt610 A d) := by
  have np : 0 < N := by rw [← hn]; positivity
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h|h
    · subst A
      exact ⟨V,by simp,by simp [pairsAt,loadAt,debt610]⟩
    obtain ⟨i,hi,last⟩ := choose610 A p d _ h (fun j => (pos j).le) nn diag rfl small
    let B := A.erase i
    have sub : B ⊆ A := erase_subset i A
    have gone : i ∉ B := notMem_erase _ _
    have rest : (∑ j ∈ B, p j) < 1 := by
      unfold B
      linarith only [pos i, add_sum_erase A p hi, small]
    obtain ⟨U,hu,cost⟩ := ih B (erase_ssubset hi)
      (fun j hj k hk => bound j (sub hj) k (sub hk)) rest
    have prev : ∑ j ∈ B, ((U j).card:ℝ) = N*(∑ j ∈ B, p j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      obtain ⟨t,e⟩ := hu j hj
      rw [e,shift_size,mass]
    have used (j) (hj : j ∈ B) :
        ((V i).card:ℝ)^2*(U j).card ≤
        (∑ t, ((hit (V i) (U j) t).card:ℝ)^2) + N^3 * p i * d i j := by
      obtain ⟨t,e⟩ := hu j hj
      rw [e,shift_size,adjust599]
      exact bound i hi j (sub hj) (Ne.symm (mem_erase.mp hj).1)
    have charges := sum_le_sum used
    rw [← mul_sum,prev,mass,sum_add_distrib,← mul_sum] at charges
    have sameCost : (∑ j ∈ B, d i j) = ∑ j ∈ A, d i j := by
      simpa only [diag, zero_add] using add_sum_erase A (d i) hi
    rw [sameCost] at charges
    obtain ⟨t,main⟩ := greedy592 (V i) B U _ _ _ (mass i) prev hn
    have paid : (∑ x ∈ shift (V i) (-t), (loadAt B U x:ℝ)) ≤
        N * (f609 (∑ j ∈ A, p j)*debt610 A d - f609 (∑ j ∈ B, p j)*debt610 B d) := by
      rw [← Nat.cast_sum,insert599,Nat.cast_sum]
      have pi := pos i
      apply le_of_mul_le_mul_left _ (show 0 < N^2*p i*(1-∑ j ∈ B, p j) from
        mul_pos (by positivity) (sub_pos.mpr rest))
      change (∑ j ∈ A, d i j) ≤ (1-(∑ j ∈ B, p j)) *
        (f609 (∑ j ∈ A, p j)*debt610 A d - f609 (∑ j ∈ B, p j)*debt610 B d) at last
      linarith only [main,charges,mul_le_mul_of_nonneg_left last
        (show 0 ≤ N^3*p i by positivity)]
    let W := Function.update U i (shift (V i) (-t))
    have hw : W i = shift (V i) (-t) := by simp [W]
    have away (j) (hj : j ∈ B) : W j = U j := by simp [W, (mem_erase.mp hj).1]
    have same : loadAt B W = loadAt B U := by
      funext x
      unfold loadAt
      rw [filter_congr (fun j hj => show x ∈ W j ↔ x ∈ U j by rw [away j hj])]
    refine ⟨W,?_,?_⟩
    · intro j hj
      by_cases ne : j = i
      · subst j; exact ⟨-t,hw⟩
      have m := mem_erase.mpr ⟨ne,hj⟩
      rw [away j m]
      exact hu j m
    have hp : pairsAt B W = pairsAt B U := by unfold pairsAt; rw [same]
    have new := grow B W i gone
    rw [show insert i B = A from insert_erase hi, hw,hp,same] at new
    rw [new, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    linarith only [cost,paid]
end Gap

namespace Gap

set_option maxHeartbeats 800000 in
theorem rate803 (s D : ℝ) (near : |s-37/50| ≤ 67/500)
    (pay : D ≤ 251/2000+17/50*(s-37/50)-9/5*(s-37/50)^2) :
    f609 s*D ≤ 47/150-2*(1-s)/3 := by
  rw [abs_le] at near
  have hp := pos609 s (by linarith)
  have h : 0 < 1-s := by linarith
  have g : 0 ≤ g609 s := by
    unfold g609
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    unfold den609
    nlinarith [sq_nonneg (1-s)]
  apply (mul_le_mul_of_nonneg_left pay (div_nonneg g h.le : 0 ≤ f609 s)).trans
  have bd : 0 ≤ (47/150-2*(1-s)/3)*(1-s)*12*den609 s -
      (6*den609 s-s*(2-s))*(251/2000+17/50*(s-37/50)-9/5*(s-37/50)^2) := by
    unfold den609
    rcases le_total s (37/50) with lo|hi
    · let x := s-303/500
      let y := 37/50-s
      have xp : 0 ≤ x := by unfold x;linarith
      have yp : 0 ≤ y := by unfold y;linarith
      have z : 0 ≤ 29137698884/503778025*y^4+8647430904/100755605*x*y^3+
          653635871/20151121*x^2*y^2+52974500/20151121*x^3*y+10873500/20151121*x^4 := by
        positivity
      unfold x y at z
      linarith only [z]
    · let x := s-37/50
      let y := 437/500-s
      have xp : 0 ≤ x := by unfold x;linarith
      have yp : 0 ≤ y := by unfold y;linarith
      have z : 0 ≤ 10873500/20151121*y^4+34013500/20151121*x*y^3+
          596752871/20151121*x^2*y^2+2986576516/100755605*x^3*y+1781476944/503778025*x^4 := by
        positivity
      unfold x y at z
      linarith only [z]
  unfold g609
  field_simp
  linarith only [bd]
end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
theorem select805 (C w : I → I → ℝ) (p : I → ℝ) (e : ℝ)
    (diag : ∀ i, w i i=0) (wn : ∀ i j, 0 ≤ w i j)
    (sym : ∀ i j, C i j=C j i) (cn : ∀ i j, 0 ≤ C i j) (cp : ∀ i j, C i j ≤ p i)
    (wp : ∀ i j, w i j * p i * p j = p i*p j-C i j*p j)
    (pos : ∀ i, 0 < p i) (full : ∑ i,p i=1)
    (small : (∑ i,p i^2) ≤ 73/1000) (he : e ≤ 1) (sz : 37/50 ≤ e)
    (enough : (1-e)*(37/50)^2 + (9/20)*((∑ i,p i^2)/(37/50)^2)^2 ≤ 251/2000)
    (rich : e*(∑ i,p i)*(∑ i,p i^2) ≤ ∑ i, ∑ j, p i*p j*C i j) :
    ∃ B : Finset I, |(∑ i ∈ B,p i)-37/50| ≤ 67/500 ∧
      f609 (∑ i ∈ B,p i)*debt610 B (fun i j => p i*p j-C i j*p j) ≤
        47/150-2*(1-(∑ i ∈ B,p i))/3 := by
  let s : ℝ := 37/50
  have hs : 0 < s := by unfold s;norm_num
  have sz : s ≤ e*(∑ i,p i) := by simpa only [full,mul_one] using sz
  have non : 0 ≤ ∑ i,p i := sum_nonneg fun i _ => (pos i).le
  have en : 0 ≤ e := nonneg_of_mul_nonneg_left (hs.le.trans sz)
    (hs.trans_le (sz.trans (mul_le_of_le_one_left non he)))
  obtain ⟨t,x,ht,massx,bx,cl⟩ := mass799 p s pos hs (sz.trans (mul_le_of_le_one_left non he))
  have cost := save797 C w p x t sym cn cp wp ht bx cl
  have gap : 0 ≤ ∑ i,p i*(t*p i-x i^2) := by
    apply sum_nonneg
    intro i _
    apply mul_nonneg (pos i).le
    apply sub_nonneg.mpr
    rcases cl i with hi|⟨hi,q⟩
    · exact hi.le
    · simpa [hi] using q
  have idn : (∑ i,p i*(t*p i-x i^2)) = t*(∑ i,p i^2) - ∑ i,p i*x i^2 := by
    simp only [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have loss := mul_le_mul_of_nonneg_right sz gap
  rw [idn] at loss cost
  have v := spread800 p x pos
  rw [massx] at v cost
  have ok : quad670 w (fun i => p i*x i) ≤ (1-e)*s^2 := by
    linarith only [cost,loss,mul_le_mul_of_nonneg_left rich ht.le,mul_le_mul_of_nonneg_left v en]
  have box (i) : 0 ≤ p i*x i ∧ p i*x i ≤ p i :=
    ⟨mul_nonneg (pos i).le (bx i).1,mul_le_of_le_one_right (pos i).le (bx i).2⟩
  let h := (∑ i,p i^2)/s^2
  have hn : 0 ≤ h := by unfold h;positivity
  have htop : h ≤ 67/500 := by unfold h;apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr;unfold s;linarith only [small]
  have vs := spread800 p x pos
  rw [massx,full,one_mul] at vs
  have tg : s^2 ≤ t*(∑ i,p i^2) := by linarith only [vs,gap,idn]
  have high (i : I) (_ : 0 < p i*x i) (u : p i*x i < p i) : p i ≤ h := by
    have xi := lt_of_mul_lt_mul_left (show p i*x i < p i*1 by simpa using u) (pos i).le
    have tx : t*p i ≤ 1 := by
      rcases cl i with a|⟨a,_⟩
      · rw [← a];nlinarith [(bx i).1]
      · linarith
    apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
    have nz : 0 ≤ ∑ j,p j^2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_left tg (pos i).le,mul_le_mul_of_nonneg_right tx nz]
  obtain ⟨y,edge,mass,bd⟩ := round802 w p _ diag wn box h (9/5) (17/50) hn high (by norm_num)
  let B := univ.filter (fun i => y i=p i)
  have f (i) : y i = if y i=p i then p i else 0 := by
    split
    · assumption
    · exact (edge i).resolve_right (by assumption)
  have total : (∑ i ∈ B, p i) = ∑ i, y i := by
    unfold B
    rw [sum_filter]
    exact sum_congr rfl fun i _ => (f i).symm
  have q : debt610 B (fun i j => p i*p j-C i j*p j) = quad670 w y := by
    unfold B debt610 quad670
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    rw [sum_filter]
    by_cases h : y i=p i
    · rw [if_pos h]
      apply sum_congr rfl
      intro j _
      conv_rhs => rw [h,f j]
      split_ifs <;> simp [wp]
    · rw [if_neg h,f i,if_neg h]
      simp
  rw [massx] at mass bd
  have near : |(∑ i ∈ B,p i)-37/50| ≤ 67/500 := by rw [total];exact mass.trans htop
  refine ⟨B,near,rate803 _ _ near ?_⟩
  rw [q,total]
  change (1-e)*s^2 + 9/20*h^2 ≤ _ at enough
  unfold s at ok bd enough
  linarith only [ok,bd,enough]
end Gap

open Finset
namespace Gap

theorem end807 (y C : ℝ) (hy : 0 ≤ y) 
    (small : C ≤ 47/150-2*y/3) :
    -(1-y)^2+2*C+(1+2*y+y^3/2+C*(1-y+y^2/2))/den593 y < 1 := by
  have dy : 0 < den593 y := by unfold den593; positivity
  have gain : 0 ≤ 2*den593 y+(1-y+y^2/2) := by unfold den593; nlinarith
  have pay := mul_le_mul_of_nonneg_right small gain
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ dy]
  unfold den593 at pay ⊢
  have k : 0 < 3/50-47/150*y+59/300*y^2+y^3/2+y^4/2 := by
    linarith only [mul_nonneg (sq_nonneg (3/10-y)) hy,
      mul_nonneg (sq_nonneg (3/10-y)) (sq_nonneg y),sq_nonneg (3/10-y),sq_nonneg (31/100-y)]
  linarith only [pay,k]

theorem quad807 (y : ℝ) (hy : 0 ≤ y) (ub : y ≤ 2/5) (j : ℕ) :
    extra595 y j ≤ 2+y+y^2/2 - j*(1+y^2/2) +
      ((j:ℝ)*(j-1)/2)*(1-y+y^2/2) := by
  rcases j with _|_|_|j
  · simp [extra595]
  · simp [extra595]; linarith
  · norm_num [extra595]; linarith
  simp only [extra595, Nat.cast_succ]
  have low : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have two : 0 ≤ ((j:ℝ)+3)*((j:ℝ)+2)*(1-y+y^2/2-3/5) :=
    mul_nonneg (by positivity) (by nlinarith)
  have above := mul_le_mul_of_nonneg_left (show 1+y^2/2 ≤ 11/10 by nlinarith) (show (0:ℝ) ≤ (j:ℝ)+3 by positivity)
  linarith only [two,above,hy,sq_nonneg y,sq_nonneg (j:ℝ),low]

variable {G I : Type*} [AddCommGroup G] [Fintype G]

theorem start807 (f : G → ℕ) (N y C : ℝ)
    (hn : (Fintype.card G:ℝ) = N) (hy : 0 ≤ y) (ub : y ≤ 2/5)
    (mass : ∑ x, (f x:ℝ) = N*(1-y))
    (pairs : ∑ x, ((f x:ℝ)*((f x:ℝ)-1)/2) = N*C)
    (small : C ≤ 47/150-2*y/3) :
    ∑ x, price595 y (f x) < N := by
  have np : 0 < N := by rw [← hn]; positivity
  have dy : 0 < den593 y := by unfold den593; positivity
  have bd (x : G) (_ : x ∈ univ) :
      price595 y (f x) * den593 y ≤
        (y^2+y-2)*den593 y+(2+y+y^2/2) +
        (f x:ℝ)*((1+2*y)*den593 y-(1+y^2/2)) +
        ((f x:ℝ)*((f x:ℝ)-1)/2)*(2*den593 y+(1-y+y^2/2)) := by
    unfold price595
    rw [add_mul, div_mul_cancel₀ _ dy.ne']
    linarith only [quad807 y hy ub (f x)]
  have total := sum_le_sum bd
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hn,
    ← sum_mul, mass, ← sum_mul, pairs] at total
  have good := end807 y C hy small
  have r := mul_lt_mul_of_pos_right good dy
  rw [add_mul, div_mul_cancel₀ _ dy.ne'] at r
  apply lt_of_mul_lt_mul_right _ dy.le
  linarith only [total,mul_lt_mul_of_pos_left r np]
variable [DecidableEq G] [DecidableEq I]
set_option maxHeartbeats 600000 in
theorem average807 [Fintype I] (B : Finset I) (V : I → Finset G) (p : I → ℝ)
    (N : ℝ) (hn : (Fintype.card G:ℝ) = N) (pos : ∀ i, 0 < p i)
    (mass : ∀ i, ((V i).card:ℝ) = N*p i) (full : ∑ i, p i = 1)
    (d : I → I → ℝ) (nn : ∀ i j, 0 ≤ d i j) (diag : ∀ i, d i i = 0)
    (bound : ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
      ((V i).card:ℝ)^2*(V j).card ≤
        (∑ t, ((hit (V i) (V j) t).card:ℝ)^2) + N^3 * p i * d i j)
    (cover : 3/5 ≤ ∑ i ∈ B, p i) (cap : ∑ i ∈ B, p i < 1)
    (test : f609 (∑ i ∈ B, p i)*debt610 B d ≤ 47/150-2*(1-∑ i ∈ B, p i)/3) :
    ∃ t : I → G, (∑ x, price595 0 (∑ i, if x+t i ∈ V i then 1 else 0)) < N := by
  have np : 0 < N := by rw [← hn]; positivity
  obtain ⟨U,hu,cost⟩ := pack612 B V p N hn pos mass d nn diag bound cap
  have paid := cost.trans (mul_le_mul_of_nonneg_left test (show 0 ≤ 2*N by positivity))
  let D := univ \ B
  let y := ∑ i ∈ D, p i
  have yy : (∑ i ∈ B, p i) = 1-y := by
    have eq : y + (∑ i ∈ B, p i) = ∑ i, p i := sum_sdiff (subset_univ B)
    change y + (∑ i ∈ B, p i) = _ at eq
    linarith
  rw [yy, sub_sub_cancel] at paid
  have sy : y ≤ 2/5 := by linarith
  have py : 0 ≤ y := sum_nonneg fun i _ => (pos i).le
  have total : ∑ x, (loadAt B U x:ℝ) = N*(1-y) := by
    rw [← Nat.cast_sum, atotal, Nat.cast_sum, ← yy, mul_sum]
    apply sum_congr rfl
    intro i hi
    obtain ⟨d,h⟩ := hu i hi
    rw [h,shift_size,mass]
  let C := (pairsAt B U:ℝ)/(2*N)
  have pay : C ≤ 47/150-2*y/3 := by
    unfold C
    rw [div_le_iff₀ (by positivity : 0 < 2*N), mul_comm]
    exact paid
  have cp : ∑ x, ((loadAt B U x:ℝ)*((loadAt B U x:ℝ)-1)/2) = N*C := by
    unfold C
    simp only [div_eq_mul_inv, ← sum_mul, ← convert601]
    field_simp
  have start := start807 _ _ _ _ hn py sy total cp pay
  obtain ⟨t,ht⟩ := finish596 D V p (loadAt B U) N hn (fun i => (pos i).le) mass
  have chosen (i) : ∃ d : G, i ∈ B → U i = shift (V i) d := by
    by_cases h : i ∈ B
    · obtain ⟨d,e⟩ := hu i h
      exact ⟨d,fun _ => e⟩
    exact ⟨0,fun e => False.elim (h e)⟩
  choose v hv using chosen
  let u := fun i => if i ∈ B then v i else t i
  have eq (x : G) : (∑ i, if x+u i ∈ V i then 1 else 0) =
      loadAt B U x + ∑ i ∈ D, if x+t i ∈ V i then 1 else 0 := by
    rw [← sum_sdiff (subset_univ B), add_comm, loadAt, card_filter]
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp only [u,if_pos hi,hv i hi,shift_mem]
    · apply sum_congr rfl
      intro i hi
      simp only [u,if_neg (mem_sdiff.mp hi).2]
  refine ⟨u, ?_⟩
  simp_rw [eq]
  exact ht.trans_lt start
end Gap

open Finset
namespace Gap
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G]

set_option maxHeartbeats 600000 in
theorem rich808 (V : I → Finset G) (p : I → ℝ) (N : ℝ)
    (hn : (Fintype.card G:ℝ) = N) (pos : ∀ i, 0 < p i)
    (mass : ∀ i, ((V i).card:ℝ) = N*p i) (full : ∑ i, p i = 1)
    (C : I → I → ℝ) (sym : ∀ i j, C i j=C j i) (diag : ∀ i, C i i=p i)
    (cn : ∀ i j, 0 ≤ C i j) (cup : ∀ i j, C i j ≤ p i)
    (hitcost : ∀ i j, i ≠ j → N^3 * p i * p j * C i j ≤
      ∑ v, ((hit (V i) (V j) v).card:ℝ)^2)
    (S : ℝ) (sq : (∑ i,p i^2)=S) (small : S ≤ 73/1000)
    (rich : (771/1000+11/4*S^2)*S ≤ ∑ i, ∑ j,p i*p j*C i j) :
    ∃ v : I → G, (∑ x, price595 0 (∑ i, if x+v i ∈ V i then 1 else 0)) < N := by
  let w := fun i j => (p i-C i j)/p i
  have wd (i) : w i i=0 := by simp [w,diag]
  have wn (i j) : 0 ≤ w i j := div_nonneg (sub_nonneg.mpr (cup i j)) (pos i).le
  have wp (i j) : w i j * p i * p j = p i*p j-C i j*p j := by
    unfold w
    rw [div_mul_cancel₀ _ (pos i).ne',sub_mul]
  have sn : 0 ≤ S := sq ▸ sum_nonneg fun _ _ => sq_nonneg _
  have bound : S^2 ≤ (73/1000:ℝ)^2 := by nlinarith
  obtain ⟨B,hb,cost⟩ := select805 C w p (771/1000+11/4*S^2) wd wn sym cn cup wp pos full
    (by rwa [sq]) (by linarith only [bound]) (by nlinarith only [sq_nonneg S])
    (by rw [sq];norm_num;linarith only [sq_nonneg S])
    (by simpa only [full,sq,mul_one] using rich)
  rw [abs_le] at hb
  refine average807 B V p N hn pos mass full (fun i j => p i*p j-C i j*p j)
    (fun i j => sub_nonneg.mpr (mul_le_mul_of_nonneg_right (cup i j) (pos j).le))
    (by intro i; simp [diag]) ?_ (by linarith) (by linarith) cost
  intro i _ j _ ne
  rw [mass,mass]
  linarith only [hitcost i j ne]
end Gap

open Finset
namespace Gap
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G]

set_option maxHeartbeats 600000 in
theorem fork942 (V : I → Finset G) (p : I → ℝ) (N : ℝ)
    (hn : (Fintype.card G:ℝ) = N) (pos : ∀ i, 0 < p i)
    (mass : ∀ i, ((V i).card:ℝ) = N*p i) (full : ∑ i, p i = 1)
    (C : I → I → ℝ) (sym : ∀ i j, C i j=C j i) (diag : ∀ i, C i i=p i)
    (cn : ∀ i j, 0 ≤ C i j) (cup : ∀ i j, C i j ≤ p i)
    (hitcost : ∀ i j, i ≠ j → N^3 * p i * p j * C i j ≤
      ∑ v, ((hit (V i) (V j) v).card:ℝ)^2)
    (S : ℝ) (sq : (∑ i,p i^2)=S) :
    31189 ≤ 427258*S ∨
    394403936 * (∑ i, ∑ j,p i*p j*C i j) ≤ 310001494*S ∨
    ∃ v : I → G, (∑ x, price595 0 (∑ i, if x+v i ∈ V i then 1 else 0)) < N := by
  by_cases large : 31189 ≤ 427258*S
  · exact .inl large
  right
  by_cases low : 394403936 * (∑ i, ∑ j,p i*p j*C i j) ≤ 310001494*S
  · exact .inl low
  right
  have sn : 0 ≤ S := sq ▸ sum_nonneg fun _ _ => sq_nonneg _
  have small : S ≤ 73/1000 := by linarith
  refine rich808 V p N hn pos mass full C sym diag cn cup hitcost S sq small ?_
  have h : (771/1000+11/4*S^2) ≤ (393/500:ℝ) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h sn, low, sn]
end Gap

open Finset
namespace Gap
def beta944 (j : ℕ) := if j ≤ 1 then 0 else if j = 2 then 3 else j*j-2
def wt944 (j : ℕ) := if j ≤ 1 then 0 else 4*j-2+(if 6 ≤ j then 1 else 0)+(if 10 ≤ j then 1 else 0)
def tri944 (j : ℕ) := if j ≤ 2 then 0 else if j < 6 then 21*(j-1) else 18*j

lemma price944 (j : ℕ) : price595 0 j = (beta944 j : ℝ) := by
  match j with
  | 0 | 1 | 2 => norm_num [price595,den593,extra595,beta944]
  | k+3 =>
    have h : 2 ≤ (k+3)*(k+3) := by nlinarith
    simp [price595,den593,extra595,beta944,Nat.cast_sub h]
    ring

set_option maxHeartbeats 600000 in
lemma charges944 (j : ℕ) :
    let b := if 3 ≤ j then j else 0
    let p := if j = 2 then 1 else 0
    let t := if 4 ≤ j ∧ j ≤ 9 then 1 else 0
    let u := if j = 5 ∨ j = 8 ∨ j = 9 then 1 else 0
    let w := wt944 j
    let q := beta944 j
    3*(b+2*p) ≤ 2*q ∧ 2*(b+p) ≤ q ∧ 250*w ≤ 500*q+17*p ∧
    50*b+56*p+100*w+50*u ≤ 225*q ∧ 10*b+11*p+10*w+10*t ≤ 25*q ∧
    2*b+2*p+3*w+t+2*u ≤ 7*q ∧ tri944 j ≤ 6*q := by
  by_cases h : j ≤ 9
  · have hs : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have big : 10*j ≤ j*j := Nat.mul_le_mul_right _ (by omega)
  simp [wt944,beta944,tri944,show ¬j ≤ 2 by omega,show 3 ≤ j by omega,show 4 ≤ j by omega,
    show 6 ≤ j by omega,show 10 ≤ j by omega,show ¬j < 6 by omega,show ¬j ≤ 1 by omega,
    show j ≠ 2 by omega,show j ≠ 5 by omega,show j ≠ 8 by omega,show j ≠ 9 by omega,h]
  omega

lemma large944 (t j : ℕ) (ht : 4 ≤ t) (hj : t ≤ j) :
    t*j-(if j=t then 2 else 0) ≤ beta944 j := by
  by_cases e : j=t
  · subst t; simp [beta944,show ¬j ≤ 1 by omega,show j ≠ 2 by omega]
  have h := Nat.mul_le_mul_right j (show t+1 ≤ j by omega)
  rw [Nat.add_mul,one_mul] at h
  simp only [beta944, if_neg (show ¬j ≤ 1 by omega), if_neg (show j ≠ 2 by omega), if_neg e]
  omega
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

def placed (V : I → Finset G) (A : Finset I) (v : I → G) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (shift (V i) (v i)) (shift (V j) (v j))

omit [Fintype G] [DecidableEq I] in
lemma used_size (V : I → Finset G) (A : Finset I) (v : I → G) (ok : placed V A v) :
    (A.biUnion fun i => shift (V i) (v i)).card = ∑ i ∈ A, (V i).card := by
  rw [card_biUnion (show Set.PairwiseDisjoint (A : Set I) (fun i => shift (V i) (v i))
      from fun _ hi _ hj neq => ok _ hi _ hj neq)]
  simp

theorem extend_small (V : I → Finset G) (A B : Finset I)
    (small : ∀ i ∈ B, (V i).card ≤ 1) (total : ∑ i ∈ A ∪ B, (V i).card ≤ Fintype.card G)
    (p : ∃ v, placed V A v) : ∃ v, placed V (A ∪ B) v := by
  induction B using Finset.induction_on with
  | empty => simpa
  | @insert i B hi ih =>
    rw [union_insert] at total ⊢
    obtain ⟨v,hv⟩ := ih (fun j hj => small j (mem_insert_of_mem hj))
      ((sum_le_sum_of_subset (subset_insert i _)).trans total)
    by_cases mem : i ∈ A ∪ B
    · rw [insert_eq_of_mem mem]; exact ⟨v,hv⟩
    let W := (A ∪ B).biUnion fun j => shift (V j) (v j)
    have sum : (V i).card + W.card ≤ Fintype.card G := by
      rw [sum_insert mem] at total
      simpa only [W,used_size V _ v hv] using total
    obtain ⟨d,hd⟩ : ∃ d : G, Disjoint (shift (V i) d) W := by
      by_cases z : V i = ∅
      · exact ⟨0,by simp [z,shift]⟩
      obtain ⟨x,hx⟩ := card_eq_one.mp
        (le_antisymm (small i (mem_insert_self _ _)) (card_pos.mpr (nonempty_iff_ne_empty.mpr z)))
      obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
        (show W.card < (univ : Finset G).card by rw [hx,card_singleton] at sum; rw [card_univ]; omega)
      exact ⟨x-y,by simpa [shift,hx] using hy⟩
    have away (j) (hj : j ∈ A ∪ B) : Disjoint (shift (V i) d) (shift (V j) (v j)) :=
      hd.mono_right (fun x hx => mem_biUnion.mpr ⟨j,hj,hx⟩)
    refine ⟨Function.update v i d,?_⟩
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|a
    · have b := (mem_insert.mp hy).resolve_left ne.symm
      simpa only [Function.update_self,Function.update_of_ne ne.symm] using
        (show Disjoint (shift (V x) d) (shift (V y) (v y)) from away y b)
    have u : x ≠ i := fun e => mem (e ▸ a)
    rcases mem_insert.mp hy with rfl|b
    · simpa only [Function.update_self,Function.update_of_ne u] using (away x a).symm
    have t : y ≠ i := fun e => mem (e ▸ b)
    simpa only [Function.update_of_ne u,Function.update_of_ne t] using hv x a y b ne

end Gap
namespace OMA.S_mo_271115
open Gap
variable {n : ℕ} [NeZero n]

def supportAt (S : Finset (Cell n)) (j : Fin n) : Finset (Fin n) :=
  univ.filter fun r => (r,j) ∈ S

omit [NeZero n] in
lemma support_sum (S : Finset (Cell n)) :
    ∑ j, (supportAt S j).card = S.card := by
  simp only [supportAt, card_filter]
  rw [sum_comm, ← Fintype.sum_prod_type']
  simp

omit [NeZero n] in
lemma transversal_from_inj (S : Finset (Cell n)) (sz : S.card = n)
    (v h : Shifts n) (inj : Set.InjOn
      (fun p => (shiftRows h (shiftColumns v p)).2) S) :
    ∀ j : Fin n, ∃! p : Cell n, p ∈ S ∧ (shiftRows h (shiftColumns v p)).2 = j := by
  let f (p : Cell n) := (shiftRows h (shiftColumns v p)).2
  have full : S.image f = univ := eq_univ_of_card (S.image f) (by
    change Set.InjOn f (↑S) at inj
    rw [card_image_iff.mpr inj,sz,Fintype.card_fin])
  intro j
  obtain ⟨p,hp,e⟩ := mem_image.mp (show j ∈ S.image f from full.symm ▸ mem_univ j)
  exact ⟨p, ⟨hp,e⟩,fun q hq => inj hq.1 hp (hq.2.trans e.symm)⟩

def across (v : Shifts n) (p : Cell n) : Cell n := (p.2, p.1 + v p.2)
def rowView (S : Finset (Cell n)) (v : Shifts n) := supportAt (S.image (across v))

omit [NeZero n] in
lemma across_inj (v : Shifts n) : Function.Injective (across v) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  obtain ⟨rfl,e⟩ := Prod.mk.inj (show (i,x+v i) = (j,y+v j) from h)
  rw [add_right_cancel e]

theorem complete_rows (S : Finset (Cell n)) (sz : S.card = n) (v : Shifts n)
    (A : Finset (Fin n)) (small : ∀ i ∉ A, (rowView S v i).card ≤ 1)
    (pack : ∃ w, placed (rowView S v) A w) :
    ∃ h : Shifts n, ∀ j : Fin n,
      ∃! p : Cell n, p ∈ S ∧ (shiftRows h (shiftColumns v p)).2 = j := by
  have full : A ∪ (univ \ A) = univ := by ext; simp
  have p := extend_small (rowView S v) A (univ \ A)
    (fun i hi => small i (mem_sdiff.mp hi).2) (by
      rw [full,rowView,support_sum,card_image_of_injective _ (across_inj v),sz,Fintype.card_fin]) pack
  rw [full] at p
  obtain ⟨w,ok⟩ := p
  refine ⟨fun i => -w i,transversal_from_inj S sz v _ ?_⟩
  let r (x : Cell n) := x.1 + v x.2
  have pos (x : Cell n) (hx : x ∈ S) :
      x.2 - w (r x) ∈ shift (rowView S v (r x)) (w (r x)) := by
    exact mem_image.mpr ⟨x.2,mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨x,hx,rfl⟩⟩,rfl⟩
  intro x hx y hy e
  change x.2 + -w (r x) = y.2 + -w (r y) at e
  simp only [← sub_eq_add_neg] at e
  by_cases eq : r x = r y
  · rw [eq] at e
    simp only [sub_eq_add_neg] at e
    exact across_inj v (Prod.ext (add_right_cancel e) eq)
  exact (disjoint_left.mp (ok _ (mem_univ _) _ (mem_univ _) eq) (pos x hx)
    (e.symm ▸ pos y hy)).elim

end OMA.S_mo_271115

open Finset
namespace Gap

def big953 (j : ℕ) := if 3 ≤ j then j else 0
def pair953 (j : ℕ) := if j = 2 then 1 else 0
def middle953 (j : ℕ) := if 4 ≤ j ∧ j ≤ 9 then 1 else 0
def extra953 (j : ℕ) := if j = 5 ∨ j = 8 ∨ j = 9 then 1 else 0
def stage953 (k j : ℕ) := if k ≤ j then k*j-(if j=k then 2 else 0) else 0

def budget953 {n : ℕ} (f : Fin n → ℕ) : Prop :=
  let B := ∑ x, big953 (f x)
  let p := ∑ x, pair953 (f x)
  let U := ∑ x, extra953 (f x)
  let T := ∑ x, middle953 (f x)
  let w := ∑ x, wt944 (f x)
  3*(B+2*p) < 2*n ∧ 2*(B+p) < n ∧ 250*w < 500*n+17*p ∧
  50*B+56*p+100*w+50*U < 225*n ∧ 10*B+11*p+10*w+10*T < 25*n ∧
  2*B+2*p+3*w+T+2*U < 7*n ∧ (∑ x, tri944 (f x)) < 6*n ∧
  ∀ k ≥ 4, (∑ x, stage953 k (f x)) < n

theorem beta953 {n : ℕ} (f : Fin n → ℕ) (h : (∑ x, price595 0 (f x)) < (n:ℝ)) :
    budget953 f := by
  simp only [price944, ← Nat.cast_sum, Nat.cast_lt] at h
  have a := fun x => charges944 (f x)
  unfold budget953
  dsimp only [big953,pair953,extra953,middle953]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have t := sum_le_sum (s:=univ) fun x _ => (a x).1
    simp only [sum_add_distrib, ← mul_sum] at t
    omega
  · have t := sum_le_sum (s:=univ) fun x _ => (a x).2.1
    simp only [sum_add_distrib, ← mul_sum] at t
    omega
  · have t := sum_le_sum (s:=univ) fun x _ => (a x).2.2.1
    simp only [sum_add_distrib, ← mul_sum] at t
    omega
  · have t := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.1
    simp only [sum_add_distrib, ← mul_sum] at t
    omega
  · have t := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.2.1
    simp only [sum_add_distrib, ← mul_sum] at t
    omega
  · have t := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.2.2.1
    simp only [sum_add_distrib, ← mul_sum] at t
    omega
  · have t := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.2.2.2
    simp only [← mul_sum] at t
    omega
  · intro k hk
    refine lt_of_le_of_lt (sum_le_sum fun x _ => ?_) h
    unfold stage953
    split
    · exact large944 _ _ hk ‹_›
    · exact Nat.zero_le _

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def share954 (V : I → Finset (Fin n)) (i : I) := ((V i).card:ℝ)/n
noncomputable def corr954 (V : I → Finset (Fin n)) (i j : I) : ℝ :=
  if i=j then share954 V i else
    (∑ d, ((hit (V i) (V j) d).card:ℝ)^2) / ((n:ℝ)^3 * share954 V i * share954 V j)

lemma upper954 (A B : Finset (Fin n)) :
    (∑ d, ((hit A B d).card:ℝ)^2) ≤ A.card * ((A.card:ℝ) * B.card) := by
  have eq : ∑ d, (hit A B d).card = A.card*B.card := by
    simpa [mul_comm] using (anchor_count A B fun _ => 1).symm
  have b : ∑ d, ((hit A B d).card:ℝ) = (A.card:ℝ)*B.card := by exact_mod_cast eq
  rw [← b,mul_sum]
  exact sum_le_sum fun d _ => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hit_le A B d) (by positivity)

theorem selectors954 (V : I → Finset (Fin n)) (occ : ∀ i, 0 < (V i).card)
    (total : ∑ i, (V i).card = n) :
    31189 ≤ 427258*(∑ i,share954 V i^2) ∨
    394403936 * (∑ i, ∑ j,share954 V i*share954 V j*corr954 V i j) ≤ 310001494*(∑ i,share954 V i^2) ∨
    ∃ v : I → Fin n, (∑ x, price595 0 (∑ i, if x+v i ∈ V i then 1 else 0)) < (n:ℝ) := by
  have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have pos (i : I) : 0 < share954 V i := div_pos (by exact_mod_cast occ i) nn
  have mass (i : I) : ((V i).card:ℝ) = (n:ℝ)*share954 V i := by
    unfold share954
    field_simp
  have full : ∑ i, share954 V i = 1 := by
    apply mul_left_cancel₀ nn.ne'
    simp only [mul_sum,← mass,← Nat.cast_sum,total,mul_one]
  refine fork942 V (share954 V) n (by simp) pos mass full (corr954 V) ?_ ?_ ?_ ?_ ?_ _ rfl
  · intro i j
    by_cases h : i=j
    · rw [h]
    have eq := corr429 (V i) (V j) 0
    have eq' := corr429 (V j) (V i) 0
    simp only [add_zero,← sq] at eq eq'
    have hsum : ∑ d, ((hit (V i) (V j) d).card:ℝ)^2 =
        ∑ d, ((hit (V j) (V i) d).card:ℝ)^2 := by
      norm_cast
      rw [eq,eq']
      exact sum_congr rfl fun _ _ => mul_comm _ _
    simp only [corr954,if_neg h,if_neg (Ne.symm h),hsum]
    rw [mul_right_comm _ (share954 V i)]
  · intro i; simp [corr954]
  · intro i j
    unfold corr954
    split
    · exact (pos i).le
    · have := pos i; have := pos j; positivity
  · intro i j
    unfold corr954
    split
    · exact le_rfl
    · have pi := pos i
      have pj := pos j
      apply (div_le_iff₀ (by positivity)).mpr
      refine (upper954 (V i) (V j)).trans ?_
      rw [mass,mass]
      exact le_of_eq (by ring)
  · intro i j h
    have pi := pos i
    have pj := pos j
    unfold corr954
    rw [if_neg h,mul_div_cancel₀ _ (by positivity)]
end Gap

open Finset
namespace Gap

def sparse955 {n : ℕ} [NeZero n] {I : Type} [Fintype I] [DecidableEq I]
    (V : I → Finset (Fin n)) : Prop :=
  31189 ≤ 427258*(∑ i,share954 V i^2) ∨
  394403936 * (∑ i, ∑ j,share954 V i*share954 V j*corr954 V i j) ≤ 310001494*(∑ i,share954 V i^2)

def vertical955 (n : ℕ) [NeZero n] : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (V : I → Finset (Fin n)),
    (∀ i, 0 < (V i).card) → (∑ i, (V i).card) = n → sparse955 V →
    ∃ v : I → Fin n, budget953 (fun x => ∑ i, if x+v i ∈ V i then 1 else 0)

end Gap
namespace OMA.S_mo_271115
open Gap
variable {n : ℕ} [NeZero n]

theorem loads955 (S : Finset (Cell n)) (v : Shifts n) (x : Fin n) :
    (rowView S (fun j => -v j) x).card =
      ∑ j, if x+v j ∈ supportAt S j then 1 else 0 := by
  have eq : rowView S (fun j => -v j) x = univ.filter (fun j => x+v j ∈ supportAt S j) := by
    ext j
    simp only [rowView,supportAt,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨⟨y,k⟩,h,e⟩
      change (k,y + -v k) = (j,x) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      simpa [add_assoc] using h
    · intro h
      exact ⟨(x+v j,j),h,by simp [across]⟩
  rw [eq,card_filter]

end OMA.S_mo_271115
open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma large1176 (y : ℝ) (lo : 0 ≤ y) (hi : y ≤ 97/200) :
    y * price595 y 0+(1-y)*price595 y 1 < 1 := by
  have pos : 0 < den593 y := by unfold den593;positivity
  have u : y^3 ≤ (97/200:ℝ)^3 := pow_le_pow_left₀ lo hi 3
  have a : y^3*(1-y) ≤ (97/200:ℝ)^3*(1-97/200) := by
    have e : y^2 ≤ (97/200:ℝ)^2 := pow_le_pow_left₀ lo hi 2
    have p : 0 ≤ (97/200:ℝ)-y := by linarith
    have q : 0 ≤ (1-97/200:ℝ)*(y^2+97/200*y+(97/200)^2)-y^3 := by nlinarith
    nlinarith [mul_nonneg p q]
  have z : (y * price595 y 0+(1-y)*price595 y 1-1)*den593 y =
      -1+2*y+y^3*(1-y)/2 := by
    simp only [price595,extra595,Nat.cast_zero,Nat.cast_one]
    field_simp
    unfold den593
    ring
  exact sub_neg.mp (neg_of_mul_neg_left (by rw [z];linarith) pos.le)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem heavy1177 (V : I → Finset (Fin n)) (total : ∑ i, (V i).card = n)
    (j : I) (big : 103/200 ≤ share954 V j) :
    ∃ v : I → Fin n, budget953 (fun x => ∑ i, if x+v i ∈ V i then 1 else 0) := by
  have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have pos (i : I) : 0 ≤ share954 V i := div_nonneg (by positivity) nn.le
  have mass (i : I) : ((V i).card:ℝ) = (n:ℝ)*share954 V i := by
    unfold share954
    field_simp
  have full : ∑ i, share954 V i = 1 := by
    apply mul_left_cancel₀ nn.ne'
    simp only [mul_sum,← mass,← Nat.cast_sum,total,mul_one]
  let A := univ.erase j
  let y := ∑ i ∈ A, share954 V i
  have eq : share954 V j+y=1 := (add_sum_erase univ _ (mem_univ j)).trans full
  have good := large1176 y (sum_nonneg (fun i _ => pos i)) (by linarith)
  let f := fun x => if x ∈ V j then 1 else 0
  obtain ⟨v,h⟩ := finish596 A V (share954 V) f n (by simp) pos mass
  have price : (∑ x, price595 y (f x)) < (n:ℝ) := by
    have piece (x : Fin n) : price595 y (f x)=price595 y 0+
        (if x ∈ V j then price595 y 1-price595 y 0 else 0) := by
      unfold f;split <;> ring
    rw [sum_congr rfl (fun x _ => piece x),sum_add_distrib,← sum_filter,
      show univ.filter (· ∈ V j)=V j by ext;simp,sum_const,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,nsmul_eq_mul,mass j,show share954 V j=1-y by linarith]
    linarith [mul_lt_mul_of_pos_left good nn]
  let u := Function.update v j 0
  refine ⟨u,beta953 _ ?_⟩
  apply lt_of_eq_of_lt _ (h.trans_lt price)
  apply sum_congr rfl
  intro x _
  congr 1
  rw [← add_sum_erase univ _ (mem_univ j)]
  apply congrArg₂ (· + ·)
  · simp [f,u]
  apply sum_congr rfl
  intro i m
  rw [show u i=v i from Function.update_of_ne (mem_erase.mp m).1 _ _]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def remaining1178 (n : ℕ) [NeZero n] : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (V : I → Finset (Fin n)),
    (∀ i, 0 < (V i).card) → (∑ i, (V i).card) = n → sparse955 V →
    (∀ i, share954 V i < 103/200) →
    ∃ v : I → Fin n, budget953 (fun x => ∑ i, if x+v i ∈ V i then 1 else 0)

lemma finish1178 (h : remaining1178 n) : vertical955 n := by
  intro I _ _ V pos total low
  by_cases b : ∀ i, share954 V i < 103/200
  · exact h I V pos total low b
  push Not at b
  obtain ⟨j,l⟩ := b
  exact heavy1177 V total j l
end Gap

namespace Gap

def trial482 : List ℝ → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | p :: ps, f => trial482 ps (fun n => (1-p)*f n + p*f (n+1))

theorem trialAdd482 (ps : List ℝ) (f g : ℕ → ℝ) (a : ℝ) :
    trial482 ps (fun n => f n + a*g n) = trial482 ps f + a*trial482 ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
    simp only [trial482]
    rw [← ih]
    congr 1
    funext n
    ring

theorem trialMono482 (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    (f g : ℕ → ℝ) (h : ∀ n, f n ≤ g n) : trial482 ps f ≤ trial482 ps g := by
  induction ps generalizing f g with
  | nil => exact h 0
  | cons p ps ih =>
    obtain ⟨le,ge⟩ := hp p (by simp)
    exact ih (fun q hq => hp q (by simp [hq])) _ _ fun n =>
      add_le_add (mul_le_mul_of_nonneg_left (h n) (sub_nonneg.mpr ge))
        (mul_le_mul_of_nonneg_left (h (n+1)) le)

def falling482 (k n : ℕ) : ℝ := n.descFactorial k

theorem increment482 (n k : ℕ) :
    falling482 (k+1) (n+1) = falling482 (k+1) n + (k+1:ℝ)*falling482 k n := by
  unfold falling482
  rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
  by_cases h : k ≤ n
  · rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    ring
  · rw [(Nat.descFactorial_eq_zero_iff_lt).mpr (by omega : n < k)]
    simp

theorem moments482 (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p) (k : ℕ) :
    trial482 ps (falling482 k) ≤ ps.sum ^ k := by
  induction ps generalizing k with
  | nil =>
    cases k <;> simp [trial482,falling482]
  | cons p ps ih =>
    have h := hp p (by simp)
    have hh : ∀ q ∈ ps, 0 ≤ q := fun q hq => hp q (by simp [hq])
    have hn : 0 ≤ ps.sum := List.sum_nonneg hh
    cases k with
    | zero =>
      have eq : (fun n => (1-p)*falling482 0 n + p*falling482 0 (n+1)) = falling482 0 := by
        funext n
        simp [falling482]
      rw [trial482,eq,pow_zero]
      simpa using ih hh 0
    | succ k =>
      have eq : (fun n => (1-p)*falling482 (k+1) n + p*falling482 (k+1) (n+1)) =
          (fun n => falling482 (k+1) n + (p*(k+1:ℝ))*falling482 k n) := by
        funext n
        rw [increment482]
        ring
      rw [trial482,eq,trialAdd482,List.sum_cons,add_comm p]
      refine (add_le_add (ih hh (k+1)) (mul_le_mul_of_nonneg_left (ih hh k) (by positivity : 0 ≤ p*(k+1:ℝ)))).trans ?_
      have t := (Commute.all ps.sum p).pow_add_mul_le_add_pow hn (by positivity) (k+1)
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at t
      linarith

theorem tail482 (n : ℕ) :
    (if 10 < n then (n:ℝ)*((n:ℝ)+2) else 0) ≤ (143/39916800:ℝ)*falling482 11 n := by
  unfold falling482
  split
  next h =>
    have t := Nat.descFactorial_le 9 (show 9 ≤ n-2 by omega)
    rw [Nat.descFactorial_self] at t
    have q : 362880 * (n.descFactorial 2) ≤ n.descFactorial 11 := by
      rw [← Nat.descFactorial_mul_descFactorial (show 2 ≤ 11 by decide)]
      exact Nat.mul_le_mul_right _ t
    rw [Nat.descFactorial_succ,Nat.descFactorial_one] at q
    have a : (362880:ℝ)*(((n-1:ℕ):ℝ)*n) ≤ (n.descFactorial 11:ℝ) := by exact_mod_cast q
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at a
    have b : (11:ℝ) ≤ n := by exact_mod_cast h
    nlinarith
  next => positivity

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

abbrev Score1181 := ℕ → ℕ → ℝ

noncomputable def act1181 (p q : ℝ) (F : Score1181) : Score1181 := fun a b =>
  F a b + p*(F (a+1) b + F a (b+1) - 2*F a b) +
    p*q*(F (a+1) (b+1) - F (a+1) b - F a (b+1) + F a b)

noncomputable def eval1181 (p q : I → ℝ) : List I → Score1181 → ℝ
  | [], F => F 0 0
  | i::l, F => eval1181 p q l (act1181 (p i) (q i) F)

noncomputable def overlap1181 (S : Finset (Fin n)) (d : Fin n) : ℝ :=
  ((hit S S d).card:ℝ)/S.card

lemma step1181 (S : Finset (Fin n)) (pos : 0 < S.card) (x d : Fin n) (F : Score1181) (a b : ℕ) :
    (∑ u, F (a + if x+u ∈ S then 1 else 0) (b + if x+d+u ∈ S then 1 else 0)) =
    (n:ℝ)*act1181 ((S.card:ℝ)/n) (overlap1181 S d) F a b := by
  let L := F (a+1) b-F a b
  let R := F a (b+1)-F a b
  let W := F (a+1) (b+1)-F (a+1) b-F a (b+1)+F a b
  have point (u : Fin n) :
      F (a + if x+u ∈ S then 1 else 0) (b + if x+d+u ∈ S then 1 else 0) =
      F a b + (if x+u ∈ S then L else 0) + (if x+d+u ∈ S then R else 0) +
        (if x+u ∈ hit S S d then W else 0) := by
    simp only [hit,mem_filter,add_right_comm x u d,L,R,W]
    by_cases h : x+u ∈ S <;> by_cases k : x+d+u ∈ S <;> simp [h,k]
    ring
  have sum (y : Fin n) (T : Finset (Fin n)) (z : ℝ) :
      (∑ u, if y+u ∈ T then z else 0)=(T.card:ℝ)*z := by
    have e := Equiv.sum_comp (Equiv.addLeft y) (fun u => if u ∈ T then z else 0)
    refine e.trans ?_
    rw [← sum_filter,show univ.filter (· ∈ T)=T by ext;simp,sum_const,nsmul_eq_mul]
  rw [sum_congr rfl (fun u _ => point u)]
  simp only [sum_add_distrib,sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have sn : (0:ℝ)<S.card := by exact_mod_cast pos
  unfold L R W act1181 overlap1181
  field_simp
  ring
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

variable [DecidableEq I]

def level1182 (V : I → Finset (Fin n)) (A : Finset I) (v : I → Fin n) (x : Fin n) :=
  ∑ i ∈ A, if x+v i ∈ V i then 1 else 0

noncomputable def pair1182 (l : Fin n → ℕ) (F : Fin n → Score1181) :=
  ∑ d, ∑ x, F d (l x) (l (x+d))

omit [NeZero n] in
lemma add1182 (V : I → Finset (Fin n)) (A : Finset I) (v : I → Fin n)
    (i : I) (m : i ∉ A) (u x : Fin n) :
    level1182 V (insert i A) (Function.update v i u) x =
      level1182 V A v x + if x+u ∈ V i then 1 else 0 := by
  unfold level1182
  rw [sum_insert m,Function.update_self,add_comm]
  congr 1
  exact sum_congr rfl fun j p => by rw [Function.update_of_ne (by rintro rfl;contradiction)]

lemma average1182 (V : I → Finset (Fin n)) (A : Finset I) (v : I → Fin n)
    (i : I) (m : i ∉ A) (pos : 0 < (V i).card) (F : Fin n → Score1181) :
    ∃ u, pair1182 (level1182 V (insert i A) (Function.update v i u)) F ≤
      pair1182 (level1182 V A v) (fun d => act1181 (share954 V i) (overlap1181 (V i) d) (F d)) := by
  by_contra! h
  have cap := sum_lt_sum_of_nonempty univ_nonempty (fun u _ => h u)
  unfold pair1182 at cap
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm (s:=univ) (t:=univ)
    (f:=fun u d => ∑ x, F d (level1182 V (insert i A) (Function.update v i u) x)
      (level1182 V (insert i A) (Function.update v i u) (x+d)))] at cap
  apply (ne_of_lt cap)
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun u x => F d
    (level1182 V (insert i A) (Function.update v i u) x)
    (level1182 V (insert i A) (Function.update v i u) (x+d))),mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [add1182 V A v i m]
  exact (step1181 _ pos _ _ _ _ _).symm
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem choose1183 [DecidableEq I] (V : I → Finset (Fin n)) (pos : ∀ i, 0 < (V i).card)
    (l : List I) (nd : l.Nodup) (F : Fin n → Score1181) :
    ∃ v, pair1182 (level1182 V l.toFinset v) F ≤
      (n:ℝ) * (∑ d, eval1181 (share954 V) (fun i => overlap1181 (V i) d) l (F d)) := by
  induction l generalizing F with
  | nil =>
    refine ⟨fun _ => 0,?_⟩
    simp [pair1182,level1182,eval1181,mul_sum]
  | cons i l ih =>
    obtain ⟨m,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨v,h⟩ := ih nd (fun d => act1181 (share954 V i) (overlap1181 (V i) d) (F d))
    obtain ⟨u,b⟩ := average1182 V l.toFinset v i (by simpa) (pos i) F
    refine ⟨Function.update v i u,?_⟩
    rw [List.toFinset_cons];exact b.trans h

lemma linear1183 (p q : I → ℝ) (l : List I) (F G : Score1181) (a : ℝ) :
    eval1181 p q l (fun x y => F x y+a*G x y)=
      eval1181 p q l F+a*eval1181 p q l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons i l ih =>
    rw [eval1181,eval1181,eval1181,← ih]
    congr 1
    funext x y
    unfold act1181
    ring

lemma one1183 (p q : I → ℝ) (l : List I) (f : ℕ → ℝ) :
    eval1181 p q l (fun x _ => f x) = trial482 (l.map p) f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [eval1181,List.map_cons,trial482,← ih]
    congr 1
    funext x y
    unfold act1181
    ring

lemma tail1183 (p q : I → ℝ) (l : List I) (pos : ∀ i, 0 ≤ p i)
    (full : (l.map p).sum=1) (F : Score1181) (a : ℝ) (lo : 0 ≤ a) :
    eval1181 p q l (fun x y => F x y+a*falling482 11 x) ≤ eval1181 p q l F+a := by
  rw [linear1183 p q l F (fun x _ => falling482 11 x),one1183]
  have h := moments482 (l.map p) (by
    intro z m; obtain ⟨i,_,rfl⟩ := List.mem_map.mp m;exact pos i) 11
  rw [full,one_pow] at h
  exact add_le_add le_rfl (mul_le_of_le_one_right lo h)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

def blend1184 (a b t : ℝ) := (1-t)*a+t*b

lemma blendSum1184 (s : Finset I) (f g : I → ℝ) (t : ℝ) :
    (∑ i ∈ s, blend1184 (f i) (g i) t)=blend1184 (∑ i ∈ s, f i) (∑ i ∈ s, g i) t := by
  simp only [blend1184,sum_add_distrib,mul_sum]

lemma blendEval1184 (p q : I → ℝ) (l : List I) (F G : Score1181) (t : ℝ) :
    eval1181 p q l (fun a b => blend1184 (F a b) (G a b) t)=
      blend1184 (eval1181 p q l F) (eval1181 p q l G) t := by
  induction l generalizing F G with
  | nil => rfl
  | cons i l ih =>
    rw [eval1181,eval1181,eval1181,← ih]
    congr 1
    funext a b
    unfold blend1184 act1181
    ring

lemma congr1184 (p q r : I → ℝ) (l : List I) (h : ∀ i ∈ l, q i=r i) (F : Score1181) :
    eval1181 p q l F=eval1181 p r l F := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih =>
    rw [eval1181,eval1181,h i (by simp)]
    exact ih (fun j m => h j (by simp [m])) _

def separate1184 [DecidableEq I] (f : (I → ℝ) → ℝ) :=
  ∀ (q : I → ℝ) (i : I),
    f q=blend1184 (f (Function.update q i 0)) (f (Function.update q i 1)) (q i)

lemma affine1184 [DecidableEq I] (p : I → ℝ) (l : List I) (nd : l.Nodup) (F : Score1181) :
    separate1184 (fun q => eval1181 p q l F) := by
  intro q i
  induction l generalizing F with
  | nil => simp only [eval1181,blend1184];ring
  | cons j l ih =>
    obtain ⟨m,n⟩ := List.nodup_cons.mp nd
    simp only [eval1181]
    by_cases h : j=i
    · subst j
      have u (a : ℝ) (G : Score1181) : eval1181 p (Function.update q i a) l G = eval1181 p q l G :=
        congr1184 _ _ _ l (fun j t => Function.update_of_ne (by rintro rfl;contradiction) _ _) _
      rw [u,u,Function.update_self,Function.update_self,← blendEval1184]
      congr 1
      funext a b
      unfold blend1184 act1181
      ring
    rw [Function.update_of_ne h,Function.update_of_ne h]
    exact ih n _
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

variable [DecidableEq I]

lemma cube1185 (f : (I → ℝ) → ℝ) (sep : separate1184 f) (s : Finset I)
    (q : I → ℝ) (range : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    ∃ r : I → ℝ, f q ≤ f r ∧ (∀ i ∈ s, r i=0 ∨ r i=1) ∧ ∀ i ∉ s, r i=q i := by
  induction s using Finset.induction_on generalizing q with
  | empty => exact ⟨q,le_rfl,by simp,by simp⟩
  | @insert i s m ih =>
    have pick : ∃ t : ℝ, (t=0 ∨ t=1) ∧ f q ≤ f (Function.update q i t) := by
      have l := sep q i
      unfold blend1184 at l
      obtain ⟨a,b⟩ := range i
      rcases le_total (f (Function.update q i 0)) (f (Function.update q i 1)) with c|c
      · exact ⟨1,.inr rfl,by nlinarith⟩
      exact ⟨0,.inl rfl,by nlinarith⟩
    obtain ⟨t,p,h⟩ := pick
    obtain ⟨r,a,b,c⟩ := ih (Function.update q i t) (by
      intro j
      by_cases g : j=i
      · subst j;rw [Function.update_self];rcases p with rfl|rfl <;> norm_num
      rw [Function.update_of_ne g];exact range j)
    refine ⟨r,h.trans a,?_,?_⟩
    · intro j l
      rcases mem_insert.mp l with rfl|v
      · rwa [c _ m,Function.update_self]
      exact b _ v
    intro j l
    simp only [mem_insert,not_or] at l
    rw [c _ l.2,Function.update_of_ne l.1]

noncomputable def prod1185 (q : I → ℝ) (i j : I) := if i=j then q i else q i*q j

lemma affineProd1185 (i j : I) : separate1184 (fun q => prod1185 q i j) := by
  intro q k
  by_cases a : i=k
  · subst i
    by_cases b : j=k
    · subst j;simp [prod1185,blend1184]
    simp [prod1185,blend1184,b,Ne.symm b]
  by_cases b : j=k
  · subst j;simp [prod1185,blend1184,a];ring
  simp only [prod1185,Function.update_of_ne a,Function.update_of_ne b,blend1184]
  ring

variable [Fintype I]

noncomputable def adjust1185 (a : I → ℝ) (B : I → I → ℝ) (c : ℝ) (q : I → ℝ) :=
  c+(∑ i, a i*q i)+(∑ i, ∑ j, B i j*prod1185 q i j)

lemma affineAdjust1185 (a : I → ℝ) (B : I → I → ℝ) (c : ℝ) :
    separate1184 (adjust1185 a B c) := by
  intro q k
  have one (i) : a i*q i=blend1184 (a i*Function.update q k 0 i) (a i*Function.update q k 1 i) (q k) := by
    by_cases h : i=k
    · subst i;simp [blend1184];ring
    simp [blend1184,h];ring
  have two (i j) : B i j*prod1185 q i j=blend1184 (B i j*prod1185 (Function.update q k 0) i j)
      (B i j*prod1185 (Function.update q k 1) i j) (q k) := by
    have h := affineProd1185 i j q k
    dsimp only at h
    rw [h]
    unfold blend1184;ring
  unfold adjust1185
  rw [sum_congr rfl (fun i _ => one i),sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => two i j))]
  simp only [blendSum1184]
  unfold blend1184
  ring
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma sumOverlap1186 (S : Finset (Fin n)) (pos : 0 < S.card) :
    (∑ d, overlap1181 S d)=(S.card:ℝ) := by
  have p : (0:ℝ)<S.card := by exact_mod_cast pos
  unfold overlap1181
  simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,total_hits,Nat.cast_mul]
  field_simp

lemma cross1186 (S T : Finset (Fin n)) (a : 0 < S.card) (b : 0 < T.card) :
    (∑ d, overlap1181 S d * overlap1181 T d) =
      (n:ℝ)*((∑ d, ((hit S T d).card:ℝ)^2) / ((n:ℝ)^3*(S.card/n:ℝ)*(T.card/n:ℝ))) := by
  have h := corr429 S T 0
  simp only [add_zero] at h
  have eq : (∑ d, ((hit S T d).card:ℝ)^2) =
      ∑ d, ((hit S S d).card:ℝ)*(hit T T d).card := by
    simp only [sq];exact_mod_cast h
  have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have sn : (0:ℝ)<S.card := by exact_mod_cast a
  have tn : (0:ℝ)<T.card := by exact_mod_cast b
  simp only [overlap1181,div_mul_div_comm,eq]
  simp only [div_eq_mul_inv,← sum_mul]
  field_simp

variable [DecidableEq I]

lemma expected1186 (V : I → Finset (Fin n)) (pos : ∀ i, 0 < (V i).card) (i j : I) :
    (∑ d, prod1185 (fun k => overlap1181 (V k) d) i j)=(n:ℝ)*corr954 V i j := by
  by_cases h : i=j
  · subst j
    have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
    simp only [prod1185,corr954,if_true,sumOverlap1186 _ (pos i),share954]
    field_simp
  simp only [prod1185,corr954,if_neg h]
  exact cross1186 _ _ (pos i) (pos j)

lemma adjustSum1186 [Fintype I] (V : I → Finset (Fin n)) (pos : ∀ i, 0 < (V i).card)
    (a : I → ℝ) (B : I → I → ℝ) (c : ℝ) :
    (∑ d, adjust1185 a B c (fun i => overlap1181 (V i) d)) =
      (n:ℝ)*(c+(∑ i, a i*share954 V i)+(∑ i, ∑ j, B i j*corr954 V i j)) := by
  have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  simp only [adjust1185,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add]
  congr 1
  · congr 1
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,sumOverlap1186 _ (pos i),share954]
    field_simp
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum,expected1186 V pos]
  ring
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

variable [Fintype I] [DecidableEq I]

def upper1187 (p : I → ℝ) (l : List I) (F : Score1181) (a : I → ℝ)
    (B : I → I → ℝ) (c h : ℝ) :=
  ∀ q : I → ℝ, (∀ i, q i=0 ∨ q i=1) →
    eval1181 p q l F + h + adjust1185 a B c q < 0

def lower1187 (n : ℕ) [NeZero n] (F : Score1181) (h : ℝ) :=
  ∀ f : Fin n → ℕ, (∑ x, f x)=n → ¬budget953 f →
    0 ≤ pair1182 f (fun _ x y => F x y + h*falling482 11 x)

lemma extend1187 (p : I → ℝ) (l : List I) (nd : l.Nodup) (pos : ∀ i, 0 ≤ p i)
    (full : (l.map p).sum=1) (F : Score1181) (a : I → ℝ) (B : I → I → ℝ) (c h : ℝ)
    (lo : 0 ≤ h) (high : upper1187 p l F a B c h)
    (q : I → ℝ) (b : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    eval1181 p q l (fun x y => F x y + h*falling482 11 x) + adjust1185 a B c q < 0 := by
  let f := fun u => eval1181 p u l F+h+adjust1185 a B c u
  have sep : separate1184 f := by
    intro u i
    have e := affine1184 p l nd F u i
    dsimp only at e
    unfold f
    rw [e,affineAdjust1185 a B c u i]
    unfold blend1184
    ring
  obtain ⟨r,k,g,_⟩ := cube1185 f sep univ q b
  exact lt_of_le_of_lt (add_le_add_left (tail1183 p q l pos full F h lo) _)
    (k.trans_lt (high r (fun i => g i (mem_univ i))))

omit [DecidableEq I] in
lemma total1187 (V : I → Finset (Fin n)) (total : ∑ i, (V i).card = n) (v : I → Fin n) :
    (∑ x, level1182 V univ v x)=n := by
  unfold level1182
  rw [sum_comm]
  apply Eq.trans _ total
  refine sum_congr rfl fun i _ => ?_
  have h := Equiv.sum_comp (Equiv.addRight (v i)) (fun x => if x ∈ V i then 1 else (0 : ℕ))
  exact h.trans (by simp)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

variable [Fintype I] [DecidableEq I]

theorem shifts1188 (V : I → Finset (Fin n)) (pos : ∀ i, 0 < (V i).card)
    (total : ∑ i, (V i).card = n) (l : List I) (nd : l.Nodup) (all : l.toFinset=univ)
    (F : Score1181) (a : I → ℝ) (B : I → I → ℝ) (c h : ℝ) (lo : 0 ≤ h)
    (mean : 0 ≤ c+(∑ i, a i*share954 V i)+(∑ i, ∑ j, B i j*corr954 V i j))
    (low : lower1187 n F h) (high : upper1187 (share954 V) l F a B c h) :
    ∃ v : I → Fin n, budget953 (fun x => ∑ i, if x+v i ∈ V i then 1 else 0) := by
  let G : Fin n → Score1181 := fun _ x y => F x y+h*falling482 11 x
  let q := fun d i => overlap1181 (V i) d
  let p := share954 V
  have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have nonneg (i) : 0 ≤ p i := div_nonneg (by positivity) nn.le
  have full : (l.map p).sum=1 := by
    rw [← List.sum_toFinset _ nd,all]
    unfold p share954
    simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,total]
    exact mul_inv_cancel₀ nn.ne'
  have bound (d i) : 0 ≤ q d i ∧ q d i ≤ 1 := by
    have vi : (0:ℝ)<(V i).card := by exact_mod_cast pos i
    exact ⟨div_nonneg (by positivity) vi.le,(div_le_one vi).mpr (by exact_mod_cast hit_le _ _ _)⟩
  have neg : (∑ d, (eval1181 p (q d) l (G d)+adjust1185 a B c (q d))) < ∑ _ : Fin n, (0:ℝ) :=
    sum_lt_sum_of_nonempty univ_nonempty (fun d _ =>
      extend1187 p l nd nonneg full F a B c h lo high _ (bound d))
  rw [sum_add_distrib,sum_const_zero] at neg
  have pay : 0 ≤ ∑ d, adjust1185 a B c (q d) := by
    unfold q
    rw [adjustSum1186 V pos]
    exact mul_nonneg nn.le mean
  have win : (∑ d, eval1181 p (q d) l (G d)) < 0 := by linarith
  obtain ⟨v,g⟩ := choose1183 V pos l nd G
  rw [all] at g
  refine ⟨v,?_⟩
  by_contra no
  exact (not_lt_of_ge (low _ (total1187 V total v) no)) (g.trans_lt (mul_neg_of_pos_of_neg nn win))
end Gap

open Finset
namespace Gap

abbrev IX := Fin 10
abbrev Vec1195 := IX → ℤ
abbrev Mat1195 := IX → Vec1195

def gram1195 (w : List Vec1195) (i j : IX) : ℤ :=
  (w.map (fun v => v i * v j)).sum

noncomputable def dot1195 (x : IX → ℝ) (g : Vec1195) := ∑ i, x i * g i

noncomputable def form1195 (x : IX → ℝ) (M : Mat1195) :=
  ∑ i, ∑ j, x i * x j * (M i j : ℝ)

lemma formAdd1195 (x : IX → ℝ) (M N : Mat1195) :
    form1195 x (fun i j => M i j + N i j) = form1195 x M + form1195 x N := by
  simp only [form1195,Int.cast_add,mul_add,sum_add_distrib]

lemma rank1195 (x : IX → ℝ) (v w : Vec1195) :
    form1195 x (fun i j => v i * w j) = dot1195 x v * dot1195 x w := by
  simp only [dot1195,form1195,Int.cast_mul,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma gramPos1195 (x : IX → ℝ) (w : List Vec1195) :
    0 ≤ form1195 x (gram1195 w) := by
  induction w with
  | nil => simp [form1195,gram1195]
  | cons v w ih =>
    have e : gram1195 (v::w) = fun i j => v i*v j+gram1195 w i j := by
      funext i j
      simp [gram1195]
    rw [e,formAdd1195,rank1195]
    exact add_nonneg (mul_self_nonneg _) ih

end Gap

open Finset
namespace Gap

def cone1196 (g : Vec1195) (M : Mat1195) :=
  ∀ x : IX → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ dot1195 x g → 0 ≤ form1195 x M

def checks1196 (g : Vec1195) (M : Mat1195) (d : ℤ) (v : Vec1195) (w : List Vec1195) :=
  0 < d ∧ (∀ i, 0 ≤ v i) ∧ ∀ i j,
    v i * g j + g i * v j + gram1195 w i j ≤ d * M i j

theorem coneOf1196 {g : Vec1195} {M : Mat1195} (d : ℤ) (v : Vec1195)
    (w : List Vec1195) (ok : checks1196 g M d v w) : cone1196 g M := by
  obtain ⟨hd,hv,e⟩ := ok
  intro x hx hg
  have pos : 0 ≤ dot1195 x v := sum_nonneg fun i _ =>
    mul_nonneg (hx i) (by exact_mod_cast hv i)
  have lower : 0 ≤ form1195 x (fun i j => v i*g j + g i*v j + gram1195 w i j) := by
    rw [formAdd1195,formAdd1195,rank1195,rank1195]
    exact add_nonneg (add_nonneg (mul_nonneg pos hg) (mul_nonneg hg pos)) (gramPos1195 x w)
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ)<d by exact_mod_cast hd)
  refine lower.trans ?_
  simp only [form1195,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.mpr (e i j))
    (mul_nonneg (hx i) (hx j))
  rw [Int.cast_mul d,mul_left_comm] at h
  exact h

end Gap

open Finset
namespace Gap

def tilt1198 (i j : IX) (g : Vec1195) : Vec1195 :=
  fun k => g k + if k=j then g i else 0

def skew1198 (i j : IX) (M : Mat1195) : Mat1195 := fun k =>
  tilt1198 i j (fun l => tilt1198 i j (fun a => M a l) k)

noncomputable def rise1198 (i j : IX) (x : IX → ℝ) : IX → ℝ :=
  fun k => x k + if k=i then x j else 0

lemma shift1198 (i j : IX) (x c : IX → ℝ) :
    (∑ k, x k * (c k + if k=j then c i else 0)) = ∑ k, rise1198 i j x k * c k := by
  simp [rise1198,add_mul,mul_add,sum_add_distrib,ite_mul,mul_ite]

lemma dot1198 (i j : IX) (x : IX → ℝ) (g : Vec1195) :
    dot1195 x (tilt1198 i j g) = dot1195 (rise1198 i j x) g := by
  simp only [dot1195,tilt1198,Int.cast_add,apply_ite Int.cast,Int.cast_zero]
  exact shift1198 i j x (fun k => g k)

lemma form1198 (i j : IX) (x : IX → ℝ) (M : Mat1195) :
    form1195 x (skew1198 i j M) = form1195 (rise1198 i j x) M := by
  simp only [form1195,mul_assoc,← mul_sum]
  change (∑ k, x k * dot1195 x (skew1198 i j M k)) = _
  unfold skew1198
  simp only [dot1198]
  simp only [dot1195,mul_sum]
  rw [sum_comm,sum_comm (f:=fun k l => rise1198 i j x k * (rise1198 i j x l * (M k l : ℝ)))]
  refine sum_congr rfl fun l _ => ?_
  have h := congrArg (fun z => rise1198 i j x l * z)
    (dot1198 i j x (fun k => M k l))
  simp only [dot1195,mul_sum] at h
  convert h using 1 <;> exact sum_congr rfl fun k _ => by ring

end Gap

open Finset
namespace Gap

lemma side1199 {g : Vec1195} {M : Mat1195} {i j : IX} (ne : i ≠ j)
    (test : cone1196 (tilt1198 i j g) (skew1198 i j M))
    (x : IX → ℝ) (pos : ∀ a, 0 ≤ x a) (ok : 0 ≤ dot1195 x g)
    (h : x j ≤ x i) : 0 ≤ form1195 x M := by
  let y := fun k => x k - if k=i then x j else 0
  have he : rise1198 i j y=x := by
    funext a
    simp [rise1198,y,ne.symm]
  have p (a) : 0 ≤ y a := by
    unfold y
    split
    · subst a
      exact sub_nonneg.mpr h
    · simpa using pos a
  simpa only [form1198,he] using test y p (by rw [dot1198,he];exact ok)

lemma both1199 {g : Vec1195} {M : Mat1195} (i j : IX) (ne : i ≠ j)
    (l : cone1196 (tilt1198 i j g) (skew1198 i j M))
    (r : cone1196 (tilt1198 j i g) (skew1198 j i M)) : cone1196 g M := by
  intro x p ok
  exact (le_total (x j) (x i)).elim (side1199 ne l x p ok) (side1199 ne.symm r x p ok)

end Gap

open Finset
namespace Gap
def g_1 : Vec1195 := (fun i => [-7938000,3834054,5292000,5953500,6350400,7276500,7371000,7441875,7497000,7938000].getD i.val 0)
def g_2 : Vec1195 := (fun i => [-7938000,3633840,5586000,6174000,6879600,7350000,7434000,7717500,7742000,7938000].getD i.val 0)
def g_3 : Vec1195 := (fun i => [-7938000,-7938000,10584000,12899250,14288400,15876000,15876000,15876000,15876000,15876000].getD i.val 0)
def g_4 : Vec1195 := (fun i => [-7938000,-7938000,-7938000,19845000,23814000,23814000,23814000,23814000,23814000,23814000].getD i.val 0)
def g_5 : Vec1195 := (fun i => [-7938000,-7938000,-7938000,-7938000,28576800,31752000,31752000,31752000,31752000,31752000].getD i.val 0)
def g_6 : Vec1195 := (fun i => [-7938000,-7938000,-7938000,-7938000,-7938000,37044000,39690000,39690000,39690000,39690000].getD i.val 0)
def g_7 : Vec1195 := (fun i => [-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,45360000,47628000,47628000,47628000].getD i.val 0)
def g_8 : Vec1195 := (fun i => [-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,53581500,55566000,55566000].getD i.val 0)
def g_9 : Vec1195 := (fun i => [-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,61740000,63504000].getD i.val 0)
def g_10 : Vec1195 := (fun i => [-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,69854400].getD i.val 0)
def g_11 : Vec1195 := (fun i => [-7938000,3969000,3969000,3969000,3969000,3969000,3969000,3969000,3969000,3969000].getD i.val 0)
def g_12 : Vec1195 := (fun i => [-7938000,0,7938000,7938000,7938000,7938000,7938000,7938000,7938000,7938000].getD i.val 0)
def g_13 : Vec1195 := (fun i => [-7938000,3333960,5821200,7144200,7302960,7938000,7938000,7938000,7938000,7938000].getD i.val 0)
def g_14 : Vec1195 := (fun i => [-7938000,3402000,5670000,6520500,7257600,7560000,7614000,7938000,7938000,7938000].getD i.val 0)
def R_0 : Mat1195 := (fun j => [(fun i => [-804462702,-721856578,519572848,1147665800,1749676686,2312937803,2855032234,3217562811,3350608830,3350608830].getD i.val 0),
  (fun i => [-721856578,1067447030,221554748,-204422263,-650181731,-1000091090,-1307156547,-948426411,273200793,2436454874].getD i.val 0),
  (fun i => [519572848,221554748,65491160,-62074692,-156030769,-226072243,-290339180,-206367989,-36973150,-467655201].getD i.val 0),
  (fun i => [1147665800,-204422263,-62074692,58929771,145865683,210382242,270030335,191561140,35417461,445003474].getD i.val 0),
  (fun i => [1749676686,-650181731,-156030769,145865683,418916860,629940088,821979404,588269446,85885054,1094803289].getD i.val 0),
  (fun i => [2312937803,-1000091090,-226072243,210382242,629940088,954639920,1244670991,898036850,123497402,1575896237].getD i.val 0),
  (fun i => [2855032234,-1307156547,-290339180,270030335,821979404,1244670991,1619428541,1199804813,157705942,2019544730].getD i.val 0),
  (fun i => [3217562811,-948426411,-206367989,191561140,588269446,898036850,1199804813,847447780,113120999,1433128784].getD i.val 0),
  (fun i => [3350608830,273200793,-36973150,35417461,85885054,123497402,157705942,113120999,21064506,265382482].getD i.val 0),
  (fun i => [3350608830,2436454874,-467655201,445003474,1094803289,1575896237,2019544730,1433128784,265382482,3350608830].getD i.val 0)].getD j.val (fun _ => 0))
def R_1 : Mat1195 := (fun j => [(fun i => [-1495107,-769303,993361,1874842,2707448,3498363,4278014,5050464,5818195,6226628].getD i.val 0),
  (fun i => [-769303,1282353,208875,-332979,-854454,-501670,-227187,-100655,-41153,-223410].getD i.val 0),
  (fun i => [993361,208875,10944,-30212,-77588,-45328,-20485,-8765,-3581,-252582].getD i.val 0),
  (fun i => [1874842,-332979,-30212,87021,221549,130798,59236,26840,13285,666605].getD i.val 0),
  (fun i => [2707448,-854454,-77588,221549,569768,334791,152553,70773,29480,1739180].getD i.val 0),
  (fun i => [3498363,-501670,-45328,130798,334791,196426,88906,39429,16632,1049143].getD i.val 0),
  (fun i => [4278014,-227187,-20485,59236,152553,88906,40684,41877,47185,484963].getD i.val 0),
  (fun i => [5050464,-100655,-8765,26840,70773,39429,41877,8126,3816,204207].getD i.val 0),
  (fun i => [5818195,-41153,-3581,13285,29480,16632,47185,3816,1542,142489].getD i.val 0),
  (fun i => [6226628,-223410,-252582,666605,1739180,1049143,484963,204207,142489,6226628].getD i.val 0)].getD j.val (fun _ => 0))
def R_2 : Mat1195 := (fun j => [(fun i => [-20287331000,-8891385000,12963028000,24683901000,29848350000,45679833000,56147195000,66079337000,76544147000,84558022000].getD i.val 0),
  (fun i => [-8891385000,15217965000,2087167000,-4911407000,-6912729000,-17885672000,-25211736000,-32534431000,-32883192000,-17791253000].getD i.val 0),
  (fun i => [12963028000,2087167000,1596278000,-2269986000,-8591926000,-1900626000,-3899384000,-5371701000,-5151476000,-11420747000].getD i.val 0),
  (fun i => [24683901000,-4911407000,-2269986000,3596773000,11886126000,5048457000,8881335000,11593407000,11582769000,16533583000].getD i.val 0),
  (fun i => [29848350000,-6912729000,-8591926000,11886126000,48396476000,4894172000,14602497000,20679868000,19660325000,60239315000].getD i.val 0),
  (fun i => [45679833000,-17885672000,-1900626000,5048457000,4894172000,24477353000,29421797000,51270801000,38337043000,19359438000].getD i.val 0),
  (fun i => [56147195000,-25211736000,-3899384000,8881335000,14602497000,29421797000,41993243000,54320183000,54902015000,33161780000].getD i.val 0),
  (fun i => [66079337000,-32534431000,-5371701000,11593407000,20679868000,51270801000,54320183000,70359007000,71068195000,45015968000].getD i.val 0),
  (fun i => [76544147000,-32883192000,-5151476000,11582769000,19660325000,38337043000,54902015000,71068195000,71520287000,84558022000].getD i.val 0),
  (fun i => [84558022000,-17791253000,-11420747000,16533583000,60239315000,19359438000,33161780000,45015968000,84558022000,84558022000].getD i.val 0)].getD j.val (fun _ => 0))
def R_3 : Mat1195 := (fun j => [(fun i => [-14300452000,-2026086000,6357365000,17314496000,23353275000,29592431000,37103131000,43926915000,51868528000,59632013000].getD i.val 0),
  (fun i => [-2026086000,5772665000,749658000,-3276173000,-6014315000,-7207950000,-12988333000,-17136368000,-16897447000,-17140919000].getD i.val 0),
  (fun i => [6357365000,749658000,8568044000,-3395997000,-9968016000,-15978218000,-12762278000,-10665347000,-11410316000,-10703395000].getD i.val 0),
  (fun i => [17314496000,-3276173000,-3395997000,3025814000,6317531000,9343110000,11777320000,12771187000,13082257000,13457471000].getD i.val 0),
  (fun i => [23353275000,-6014315000,-9968016000,6317531000,17571095000,24065163000,25512719000,26918952000,28025345000,27891385000].getD i.val 0),
  (fun i => [29592431000,-7207950000,-15978218000,9343110000,24065163000,35813970000,36178720000,36950205000,38027472000,36940125000].getD i.val 0),
  (fun i => [37103131000,-12988333000,-12762278000,11777320000,25512719000,36178720000,43729113000,49939190000,50674415000,50512335000].getD i.val 0),
  (fun i => [43926915000,-17136368000,-10665347000,12771187000,26918952000,36950205000,49939190000,59632013000,59632013000,59632013000].getD i.val 0),
  (fun i => [51868528000,-16897447000,-11410316000,13082257000,28025345000,38027472000,50674415000,59632013000,59632013000,59632013000].getD i.val 0),
  (fun i => [59632013000,-17140919000,-10703395000,13457471000,27891385000,36940125000,50512335000,59632013000,59632013000,59632013000].getD i.val 0)].getD j.val (fun _ => 0))
def test1200 (t : Fin 14) : Vec1195 := [g_1,g_2,g_3,g_4,g_5,g_6,g_7,g_8,g_9,g_10,g_11,g_12,g_13,g_14].getD t.val g_1
def matrix1200 (m : Fin 4) : Mat1195 := [R_0,R_1,R_2,R_3].getD m.val R_0
def cones1200 (M : Mat1195) := ∀ t, cone1196 (test1200 t) M
set_option maxHeartbeats 14000000 in
theorem matrixValid0 : cones1200 R_0 := by
  have valid0_1 : cone1196 g_1 R_0 := by
    apply coneOf1196 10000 (fun i => [1500767,0,0,0,0,0,0,0,3,35].getD i.val 0)
      [(fun i => [3853762,-3143595,-772743,723649,2044991,3059481,3967108,2851963,426302,5430955].getD i.val 0),
       (fun i => [964322,-889681,240138,-256014,83108,430894,675258,583479,-169219,-2000264].getD i.val 0),
       (fun i => [1938,-2450,3267,-3322,-2646,-1284,-682,338,8,49501].getD i.val 0),
       (fun i => [-6061,7262,-8533,8690,6624,2713,897,-1562,-15049,67636].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid0_2 : cone1196 g_2 R_0 := by
    apply coneOf1196 100000000 (fun i => [14165966135,0,0,0,0,0,0,0,38464,354562].getD i.val 0)
      [(fun i => [372455103,-313040676,-77611985,72723463,204357075,305298375,395700563,284328717,42866792,545914063].getD i.val 0),
       (fun i => [75670732,-93474905,22899076,-24564350,11230965,47494802,73235895,62451973,-16312752,-192199135].getD i.val 0),
       (fun i => [56469,-317053,337164,-343971,-242302,-84848,-4596,85390,956,5037686].getD i.val 0),
       (fun i => [-233756,888237,-846643,865276,572982,144881,-82610,-286945,-1478866,6737289].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid0_3 : cone1196 g_3 R_0 := by
    apply coneOf1196 100 (fun i => [5603,0,0,0,0,0,0,0,0,0].getD i.val 0)
      [(fun i => [-91974,308442,78579,-73771,-203628,-302804,-391933,-281172,-43569,-554137].getD i.val 0),
       (fun i => [-6108,-107710,19323,-21208,20575,61403,91253,75388,-14333,-167013].getD i.val 0),
       (fun i => [615,976,-859,885,413,92,-160,-350,-1498,6626].getD i.val 0),
       (fun i => [-152,349,147,-216,1415,-398,-500,-347,-6,1519].getD i.val 0),
       (fun i => [-193,-585,300,-271,-1035,148,305,314,1,5011].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid0_4 : cone1196 g_4 R_0 := by
    apply coneOf1196 100000000 (fun i => [5567069196,428772,0,0,0,0,0,0,10754,1664129].getD i.val 0)
      [(fun i => [-73246011,309206829,78444710,-73606278,-203765383,-303216378,-392547161,-281681520,-43464434,-552829199].getD i.val 0),
       (fun i => [50643206,-105536975,19860917,-21771939,19202081,59350538,88583770,73482095,-14591357,-170788523].getD i.val 0),
       (fun i => [-123970,279278,-34290,39245,813194,-174347,-252198,-203329,-11343,-1127022].getD i.val 0),
       (fun i => [241606,33695,462453,-464453,1073534,-462678,-484644,-251247,56554,5035851].getD i.val 0),
       (fun i => [-862151,968710,-904842,926405,666780,139140,-109715,-323394,-1950622,11567945].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid0_5 : cone1196 g_5 R_0 := by
    apply coneOf1196 10000 (fun i => [555803,0,0,19,0,0,0,0,0,100].getD i.val 0)
      [(fun i => [747653,-3091176,-784473,736079,2037549,3031890,3925100,2816442,434762,5529604].getD i.val 0),
       (fun i => [-2453,2601,-3333,-9743,2605,1238,598,-424,1491,26760].getD i.val 0),
       (fun i => [-468745,1057471,-197938,218285,-192705,-594766,-887483,-736054,145934,1703855].getD i.val 0),
       (fun i => [-9936,12206,-12191,2632,8492,2545,-674,-3640,-17847,120205].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid0_6 : cone1196 g_6 R_0 := by
    apply coneOf1196 10000 (fun i => [554773,0,0,18,31,0,0,0,0,72].getD i.val 0)
      [(fun i => [769148,-3090679,-784575,736243,2037524,3031586,3924648,2816074,434837,5530609].getD i.val 0),
       (fun i => [-1231,3587,-141,-2239,11224,-2522,-3529,-2756,305,1621].getD i.val 0),
       (fun i => [-740,-1609,-3956,-8645,-12334,4943,5506,3195,1268,30784].getD i.val 0),
       (fun i => [-413390,1058915,-197564,217713,-193767,-596361,-889459,-737479,145748,1701304].getD i.val 0),
       (fun i => [-8320,12884,-12643,3134,8540,2456,-844,-3978,-17611,111547].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid0_7 : cone1196 g_7 R_0 := by
    apply coneOf1196 10000 (fun i => [554502,0,0,46,24,83,0,0,0,55].getD i.val 0)
      [(fun i => [776355,-3090440,-784626,736502,2037513,3031249,3924393,2815891,434877,5531180].getD i.val 0),
       (fun i => [8854,-16372,13092,-2206,-7733,-13227,3948,6513,17213,-108118].getD i.val 0),
       (fun i => [1650,-5066,88,2854,-15013,2436,5093,3946,-417,-1483].getD i.val 0),
       (fun i => [3299,-12640,-2759,-3378,-3080,-39473,15612,11297,113,19390].getD i.val 0),
       (fun i => [-394287,1059546,-197355,217749,-193965,-597668,-890387,-738037,145663,1699907].getD i.val 0),
       (fun i => [-1617,2600,-2847,-7417,-10450,17278,122,-659,1377,22474].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid0_8 : cone1196 g_8 R_0 := by
    apply both1199 0 9 (by decide)
    · apply coneOf1196 1000000 (fun i => [55388292,0,0,3776,1913,4192,0,0,0,40839652].getD i.val 0)
        [(fun i => [-8116062,31216068,7779630,-7292990,-20423850,-30482920,-39500789,-28374216,-4301179,-13902350].getD i.val 0),
         (fun i => [-9734,34520,1417,-819,-20733,133321,-36654,-27859,-206,-13].getD i.val 0),
         (fun i => [17139,-62746,-7817,6774,-156678,-13212,71759,53204,3693,5].getD i.val 0),
         (fun i => [-2585622,8358005,-1823406,1986423,-1238003,-4457249,-6752562,-5684466,1321859,63773192].getD i.val 0),
         (fun i => [1508955,-4805335,1260264,-1355745,482342,2362403,3674694,3164454,-894171,33115948].getD i.val 0)]
      unfold checks1196
      decide +kernel
    · apply coneOf1196 1000000 (fun i => [38543936,0,0,3953,3184,4997,15069,0,9,2085].getD i.val 0)
        [(fun i => [-4563939,-10796469,1919487,-2122933,2085273,6182702,9177191,7566197,-1465877,-16605563].getD i.val 0),
         (fun i => [18547486,-30833991,-7857825,7377432,20358290,30271597,39178610,28110120,4345128,55416765].getD i.val 0),
         (fun i => [186,-119651,-7556,34042,-320017,95713,37597,97904,-5687,54915].getD i.val 0),
         (fun i => [-59034214,94490,-206365,209759,185820,125001,103505,26177,131686,1607333].getD i.val 0),
         (fun i => [-229,-78019,-2251,-28872,-4034,59831,-262632,62534,13006,59661].getD i.val 0),
         (fun i => [187,67644,-50592,-73000,-44201,-2247,184883,-28608,-12022,374714].getD i.val 0),
         (fun i => [2331,-40600,-62394,83845,141000,89085,-593569,62381,-129777,618142].getD i.val 0)]
      unfold checks1196
      decide +kernel
  have valid0_9 : cone1196 g_9 R_0 := by
    apply both1199 0 8 (by decide)
    · apply coneOf1196 1000000000000 (fun i => [53418310309645,34698348734274,0,3417060811344,2608048527811,1623285852280,284039444386,1105339007106,15978265742555,0].getD i.val 0)
        [(fun i => [46215374,301404017,84725756,-46518714,-481856894,569604794,-247028589,1413835366,-677273589,-625180556].getD i.val 0),
         (fun i => [-2403615478,-27575536986,-6567572011,8085478213,21107004671,31201224681,39839266299,29338140995,52199820656,45180974142].getD i.val 0),
         (fun i => [-411568505,1446684869,346009482,-415931605,2755296572,1199302331,-1255450747,388493440,138649772,-2514059243].getD i.val 0),
         (fun i => [771803427,16077065969,833437608,6296578871,2272795134,-1516064876,-2793812287,-1098953614,-27064666709,-6094041025].getD i.val 0),
         (fun i => [-10189519,-13897512,-6188805,-1319682,85692017,-471701583,18869399,246576656,74351832,45535124].getD i.val 0),
         (fun i => [-5104429362,4066695026,207604132,385682991,-1338839880,-200324325,-1375911622,-150099398,21513708053,-1410000059].getD i.val 0),
         (fun i => [-3309634466,24097864279,-4634809081,-2798793071,-165141397,1603380015,5042990891,910303833,-16665932276,35537681105].getD i.val 0)]
      unfold checks1196
      decide +kernel
    · apply coneOf1196 10000 (fun i => [309211,65153,2,36,17,47,1,240,0,16].getD i.val 0)
        [(fun i => [2698893,10795,-36552,43111,-100851,-230466,-332108,-282506,30246,342668].getD i.val 0),
         (fun i => [-1775492,3201217,786954,-739300,-2032330,-3019232,-3906483,-2799099,-436748,-5552461].getD i.val 0),
         (fun i => [-2681513,730953,-184345,203015,-194694,-584574,-869440,-713981,136980,1595143].getD i.val 0),
         (fun i => [381586,885606,-7388,3230,101007,183598,251399,213421,122,16603].getD i.val 0),
         (fun i => [-119,71,556,2431,-4062,20852,-17583,-1628,-945,-1463].getD i.val 0),
         (fun i => [-86,37,-233,897,-9521,775,13657,-284,-72,-419].getD i.val 0),
         (fun i => [1372,-1202,-9079,5780,-5694,-42657,-27327,51943,-12293,76115].getD i.val 0),
         (fun i => [-37,-6,-4879,-9751,-8242,14638,-7313,398,387,39638].getD i.val 0),
         (fun i => [-1735,1916,-5499,960,23379,14042,51859,-74111,-8086,34791].getD i.val 0)]
      unfold checks1196
      decide +kernel
  have valid0_10 : cone1196 g_10 R_0 := by
    apply coneOf1196 1000000 (fun i => [53366472,44192686,18,87689,56049,69,9,31,24767,117].getD i.val 0)
      [(fun i => [5958832,23435148,7720828,-7431855,-20367090,-30200342,-39107114,-28105926,-4374445,-54351889].getD i.val 0),
       (fun i => [2633547,-34371380,2367799,-1294870,220773,1623737,2954534,2952118,-1029621,-19122096].getD i.val 0),
       (fun i => [-51566,-862,72762,0,0,0,37522,0,0,448230].getD i.val 0),
       (fun i => [-1582,-3591,-3375,-2917,-6232,-65957,75663,4924,237,14141].getD i.val 0),
       (fun i => [554551,6200773,510590,-1843634,2183091,6316401,9013765,6980320,-1121971,-5498477].getD i.val 0),
       (fun i => [218,-553,57,-2614,-7282,8870,8439,-5501,1963,-1835].getD i.val 0),
       (fun i => [-12676,-21369,-12917,-13769,-25869,-7832,-65950,46470,-2973,112499].getD i.val 0),
       (fun i => [2832,-6711,8318,-115820,413260,-183142,-253401,-74950,48899,-23876].getD i.val 0),
       (fun i => [-23603,-43914,-28465,-11296,44831,69432,85995,-239092,-24071,209933].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid0_11 : cone1196 g_11 R_0 := by
    apply coneOf1196 100 (fun i => [19593,0,0,0,0,0,0,0,0,1].getD i.val 0)
      [(fun i => [464644,-315938,-76728,71786,204515,306602,397796,286176,42250,538613].getD i.val 0),
       (fun i => [0,-331,329,-336,-229,-67,17,100,0,4928].getD i.val 0),
       (fun i => [-35257,-19359,333,-659,7090,14013,19464,15081,-536,-5802].getD i.val 0),
       (fun i => [-111887,80896,-25705,27173,-3350,-35510,-57622,-51166,17842,211726].getD i.val 0),
       (fun i => [-50,948,-844,864,547,98,-146,-335,-1474,6687].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid0_12 : cone1196 g_12 R_0 := by
    apply coneOf1196 1000000 (fun i => [87127862,0,0,0,0,0,0,0,374,3403].getD i.val 0)
      [(fun i => [23096954,-30965155,-7833745,7350932,20383401,30347181,39293492,28200726,4339251,55207711].getD i.val 0),
       (fun i => [86,33569,14745,-21380,135363,-38829,-48699,-33621,-585,149968].getD i.val 0),
       (fun i => [3085060,-10389811,2027090,-2209689,1808175,5767804,8642694,7192117,-1485708,-17368550].getD i.val 0),
       (fun i => [-4256045,-771404,-54366,41694,356130,622517,841567,633885,22098,299258].getD i.val 0),
       (fun i => [3213,-92953,85020,-87610,-40884,-11826,12076,31728,146677,-660886].getD i.val 0),
       (fun i => [222,-58212,30052,-27018,-105389,14587,30185,31181,210,492859].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid0_13 : cone1196 g_13 R_0 := by
    apply coneOf1196 10000 (fun i => [1299880,0,0,0,0,0,0,0,3,31].getD i.val 0)
      [(fun i => [3388513,-3140948,-773423,724323,2044720,3058201,3965108,2850237,426751,5436579].getD i.val 0),
       (fun i => [1046855,-898199,237909,-254076,88391,439167,685938,591157,-168095,-1984820].getD i.val 0),
       (fun i => [-51268,-30917,8262,-8819,2963,15048,23540,20313,12108,-63468].getD i.val 0),
       (fun i => [67203,24285,3228,-2835,-12834,-21035,-27972,-20695,8617,-27799].getD i.val 0),
       (fun i => [879,-3112,3465,-3533,-2549,-982,-199,761,13,52219].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid0_14 : cone1196 g_14 R_0 := by
    apply coneOf1196 100000000 (fun i => [13781726593,0,0,0,0,0,0,0,31048,320554].getD i.val 0)
      [(fun i => [361922321,-313081321,-77588871,72696359,204348808,305303662,395715426,284345858,42850955,545728748].getD i.val 0),
       (fun i => [80176385,-92991765,22975111,-24643395,10939244,47038212,72632425,62011139,-16355278,-192718660].getD i.val 0),
       (fun i => [-21764966,-8388566,15910,-156786,3210344,6193619,8558817,6596908,-50874,-1254688].getD i.val 0),
       (fun i => [220996,-907869,859863,-879122,-580337,-143494,88984,295416,1493609,-6709483].getD i.val 0),
       (fun i => [10997,-338950,341698,-348982,-239015,-73177,13050,100217,-1106,5135213].getD i.val 0)]
    unfold checks1196
    decide +kernel
  intro t
  fin_cases t
  · exact valid0_1
  · exact valid0_2
  · exact valid0_3
  · exact valid0_4
  · exact valid0_5
  · exact valid0_6
  · exact valid0_7
  · exact valid0_8
  · exact valid0_9
  · exact valid0_10
  · exact valid0_11
  · exact valid0_12
  · exact valid0_13
  · exact valid0_14
set_option maxHeartbeats 14000000 in
theorem matrixValid1 : cones1200 R_1 := by
  have valid1_1 : cone1196 g_1 R_1 := by
    apply both1199 0 1 (by decide)
    · apply coneOf1196 100000000 (fun i => [19392313,22867072,0,0,232,966,477,594,791,0].getD i.val 0)
        [(fun i => [3776134,806738,-1040917,2914223,7489018,4402771,2004352,887745,371356,23794292].getD i.val 0),
         (fun i => [154,2439474,2965,-8246,-7015,2137,-580,-334,-811,-68354].getD i.val 0),
         (fun i => [6546,3326,-40087,136481,152662,163063,-63183,-19303,-47219,662148].getD i.val 0),
         (fun i => [-11998436,41239,-54955,46655,197535,173762,105767,-14311,17700,2379895].getD i.val 0),
         (fun i => [-8987,4162,-11549,53622,-376048,105839,-71741,14050,6396,40856].getD i.val 0),
         (fun i => [-22128,-9739,4767,-18056,-421146,-52119,139543,49887,-17751,-59611].getD i.val 0),
         (fun i => [-1970,16387,-25252,102979,-26772,-283599,-17188,3201,1826,238886].getD i.val 0),
         (fun i => [8342,889,-2795,29757,-55510,15808,24138,-16165,1256,-165982].getD i.val 0),
         (fun i => [351238,31455,-51530,-416811,-709055,-89783,57027,-107980,6228,7058988].getD i.val 0)]
      unfold checks1196
      decide +kernel
    · apply coneOf1196 1000000 (fun i => [233931,0,0,0,0,0,0,0,0,0].getD i.val 0)
        [(fun i => [346228,-1127379,-103809,292741,751414,441195,201203,89478,37766,2347638].getD i.val 0),
         (fun i => [-155307,-7980,-362,1550,5733,3162,-50,-58,14,2444].getD i.val 0),
         (fun i => [6519,-28318,1134,-4970,28649,11391,-6449,-5487,1333,-6430].getD i.val 0),
         (fun i => [-314,1147,54,-220,-826,-522,2517,-705,3,-489].getD i.val 0),
         (fun i => [-689,-7962,2441,-13622,17751,3078,2840,2064,-477,17788].getD i.val 0),
         (fun i => [-23496,85932,3142,-23397,-56415,-34075,1296,4874,10086,86357].getD i.val 0),
         (fun i => [-6728,52635,-11230,-22404,-28153,-20529,-11985,-7715,-2966,839587].getD i.val 0)]
      unfold checks1196
      decide +kernel
  have valid1_2 : cone1196 g_2 R_1 := by
    apply both1199 0 1 (by decide)
    · apply coneOf1196 100000000 (fun i => [18459412,21663664,0,0,219,949,472,459,766,0].getD i.val 0)
        [(fun i => [4232218,801577,-1040909,2914572,7490475,4404297,2003661,886775,371372,23790594].getD i.val 0),
         (fun i => [-45,2313813,2624,-6967,-6015,2636,-694,-418,-963,-63943].getD i.val 0),
         (fun i => [5966,3296,-10262,76455,-240226,55496,15263,-22000,4248,-265696].getD i.val 0),
         (fun i => [-11202599,41035,-56104,43524,148464,166167,103364,4397,17450,2472731].getD i.val 0),
         (fun i => [-2025,-13779,20696,-88427,-63957,291137,-13964,4920,-31,-153562].getD i.val 0),
         (fun i => [-1295,4067,39199,-132546,-162989,-158101,56938,19056,47682,-657013].getD i.val 0),
         (fun i => [-5574,-7731,1580,-15597,-487934,-50402,101110,61800,-15763,80973].getD i.val 0),
         (fun i => [-4799,9613,-15767,38335,-202275,-5344,-134144,30625,6890,421312].getD i.val 0),
         (fun i => [368668,33611,-51234,-415222,-690337,-92621,64360,-113919,6397,7027003].getD i.val 0)]
      unfold checks1196
      decide +kernel
    · apply coneOf1196 10000000000 (fun i => [2200217063,0,0,0,0,0,0,824,854,0].getD i.val 0)
        [(fun i => [26095774,-112779745,-10373325,29224554,75217187,44136357,20109350,8941605,3774713,234897355].getD i.val 0),
         (fun i => [-167347,2080097,-235797,1277343,-2827657,-826861,107965,79364,159,-1300029].getD i.val 0),
         (fun i => [-19267964,-713011,-39773,158418,496425,282654,-8048,-11161,2316,398468].getD i.val 0),
         (fun i => [-541511,1658715,147689,-961637,-684535,-681757,923147,654374,-168567,2564308].getD i.val 0),
         (fun i => [15943,-88696,-6364,26391,56452,41705,-245546,75701,-1498,52458].getD i.val 0),
         (fun i => [-1681527,7941635,435896,-2940896,-4596383,-3149487,135771,490967,1022888,8680514].getD i.val 0),
         (fun i => [-211681,5545775,-1149820,-2071045,-3195957,-2163903,-1229361,-780665,-278027,83551458].getD i.val 0)]
      unfold checks1196
      decide +kernel
  have valid1_3 : cone1196 g_3 R_1 := by
    apply coneOf1196 10000000000 (fun i => [946283014,0,0,0,0,0,0,354,100,0].getD i.val 0)
      [(fun i => [7775556,-112824215,-10367408,29201264,75274178,44154374,20096482,8941202,3770947,234831331].getD i.val 0),
       (fun i => [-143850,-1486330,191800,-1056293,2129394,585955,105490,-28843,-30355,1244896].getD i.val 0),
       (fun i => [-221,89433,295,7988,-84250,-40756,198686,-78094,7115,-102200].getD i.val 0),
       (fun i => [-61443,2572984,81925,-566459,-1795194,-1052503,1240200,614822,-158704,1780295].getD i.val 0),
       (fun i => [-333652,7528560,444870,-3543705,-3763443,-2976260,-225496,487477,1006052,14732960].getD i.val 0),
       (fun i => [910358,5083665,-1213810,-1697430,-3090373,-1982856,-1154020,-807335,-389335,82907315].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid1_4 : cone1196 g_4 R_1 := by
    apply coneOf1196 100000000 (fun i => [9420485,0,1704,0,0,1,0,0,0,69652].getD i.val 0)
      [(fun i => [-37108,-77843,67981,104856,-11044,31774,-28370,8211,2756,426989].getD i.val 0),
       (fun i => [190330,-11286742,-1052871,2929200,7523606,4417361,1997302,880838,380247,23109250].getD i.val 0),
       (fun i => [-18931,48374,3338,27360,-61919,-19613,43918,-13067,4281,-190810].getD i.val 0),
       (fun i => [-4145,46786,56,-4748,-36684,45475,161,181,89,-2719].getD i.val 0),
       (fun i => [-382,-1641,-197,1330,422,858,211,-612,-368,11756].getD i.val 0),
       (fun i => [-61656,72859,-26064,114233,-147546,-26377,-61424,2122,3417,-328532].getD i.val 0),
       (fun i => [64016,-414744,6521,-18002,369864,166174,-74136,-55720,11649,-1142234].getD i.val 0),
       (fun i => [33297,799596,-53367,-310589,-456376,-309470,-259188,-182692,97150,9137056].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid1_5 : cone1196 g_5 R_1 := by
    apply coneOf1196 10000000000 (fun i => [942448096,0,150547,0,0,84,3,74,7,627181].getD i.val 0)
      [(fun i => [454212,-4699652,341201,2778867,2047373,1894549,-1182466,-1056899,-28249,2499459].getD i.val 0),
       (fun i => [1853473,-112718496,-10509503,29171834,75191084,44112606,20030503,8888477,3826515,236994799].getD i.val 0),
       (fun i => [-281516,-1575384,598365,-866831,1937946,618146,188588,33061,43898,2484196].getD i.val 0),
       (fun i => [12285,479133,-6,-40385,-377798,463300,3313,-277,224,-11546].getD i.val 0),
       (fun i => [266,3593,95,417,-3334,-1648,4617,-1351,444,-21560].getD i.val 0),
       (fun i => [201994,838207,200917,677668,-1181763,-331930,74677,122882,7454,2102303].getD i.val 0),
       (fun i => [2087,-7706,2196,10123,-516,3301,-45257,9332,14648,-707084].getD i.val 0),
       (fun i => [-334600,9534180,-565673,-3204418,-5846868,-3721298,-2043835,-1056847,879966,77647940].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid1_6 : cone1196 g_6 R_1 := by
    apply coneOf1196 100000000 (fun i => [9421111,0,700,1103,763,0,0,0,0,7419].getD i.val 0)
      [(fun i => [-188986,11273521,1047510,-2914235,-7522196,-4412959,-2001371,-888163,-380823,-23641532].getD i.val 0),
       (fun i => [453,-349801,1660,324504,129187,159678,-134263,-103238,-15438,691242].getD i.val 0),
       (fun i => [730,-40188,37676,3057,29862,15495,9146,6559,-1728,439296].getD i.val 0),
       (fun i => [-1520,50530,5659,48067,-59478,-16948,-33321,13714,5498,-177867].getD i.val 0),
       (fun i => [2655,-131378,30337,-23559,111462,49523,39879,-36146,23358,-1007808].getD i.val 0),
       (fun i => [-17153,964854,-62211,-344107,-608583,-373571,-205118,-107415,91317,7837965].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid1_7 : cone1196 g_7 R_1 := by
    apply coneOf1196 100000000 (fun i => [9423060,127,626,372,2583,46,2,1,4,9402].getD i.val 0)
      [(fun i => [-186985,11272817,1046519,-2923273,-7521299,-4412737,-2002217,-888560,-380902,-23593886].getD i.val 0),
       (fun i => [-10484,149450,14829,146581,-265489,-69434,17054,9465,-1616,369068].getD i.val 0),
       (fun i => [1053,-40543,30084,-22684,53993,16390,5130,8865,-1086,329270].getD i.val 0),
       (fun i => [-8738,341,1815,-12195,-13561,-12057,47500,-12180,-241,24018].getD i.val 0),
       (fun i => [-11263,124719,-38206,-82491,-68016,-61372,27922,33367,-22747,814985].getD i.val 0),
       (fun i => [-37523,424779,1743,-173968,-313078,-207918,90542,93037,37900,-1435157].getD i.val 0),
       (fun i => [-4973,916220,-66907,-319432,-520613,-344724,-218420,-113396,82126,7881960].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid1_8 : cone1196 g_8 R_1 := by
    apply coneOf1196 10000000000 (fun i => [942269233,0,48998,207671,376374,11375,3936167,0,0,1481430].getD i.val 0)
      [(fun i => [-1889751,112586560,10393318,-29439550,-75078077,-44104270,-20528539,-8752908,-3712522,-231590259].getD i.val 0),
       (fun i => [166277,-5702866,75348,2378359,3672192,2330595,-4926359,-19631,627155,-33451074].getD i.val 0),
       (fun i => [86663,4086352,864096,931067,-3024703,-1388236,4252715,-1336472,874618,-33270541].getD i.val 0),
       (fun i => [-9044,9316111,-1084189,-520327,-6507580,-3447744,-2352538,-1691034,692003,79004354].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid1_9 : cone1196 g_9 R_1 := by
    apply coneOf1196 10000000000 (fun i => [942260689,155553,54913,368805,230248,27278,5265726,75894,362,9192662].getD i.val 0)
      [(fun i => [-1859035,112698907,10412829,-29189388,-75174506,-44120068,-20350888,-8929726,-3768510,-233045896].getD i.val 0),
       (fun i => [22101,-1204723,-34958,2896605,692301,474696,349292,-1602153,23306,5883452].getD i.val 0),
       (fun i => [47293,-2624569,895749,-422680,1806519,1032956,5887,-22540,57294,4669660].getD i.val 0),
       (fun i => [-80194,4668092,548909,-2295832,-3070713,-1831888,8640427,-248589,-131780,-32263678].getD i.val 0),
       (fun i => [-20006,987801,114477,668292,-706313,-391791,38056,102579,-4751,871966].getD i.val 0),
       (fun i => [-277848,7536845,-82698,-1822804,-5293319,-3160732,109805,-262423,917624,15888285].getD i.val 0),
       (fun i => [-22492,4578347,-241489,-2533844,-2903952,-1719785,1070139,-127566,-557115,73700290].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid1_10 : cone1196 g_10 R_1 := by
    apply coneOf1196 10000000000 (fun i => [988726626,121923441,25752672,37997832,61955282,41860481,53567798,57579158,70919137,29642122].getD i.val 0)
      [(fun i => [9208912,33310183,-1954842,4651142,5852537,5821820,-4589707,169863,64795,-82499826].getD i.val 0),
       (fun i => [18576209,91610324,17904821,-19035727,-57936095,-32504733,-9742123,-3386745,761364,-167539974].getD i.val 0),
       (fun i => [6850678,-47241717,734791,2721863,18464972,6683354,-1134462,-7796053,1186630,-57970668].getD i.val 0),
       (fun i => [-543412,3276846,-74795,1253432,13419342,-9453632,-349145,21335,38388,4620540].getD i.val 0),
       (fun i => [-1701753,9802863,446237,-6038917,14136508,5854769,-278763,3763,1657,14491750].getD i.val 0),
       (fun i => [1354200,35854085,-364240,1910353,-594582,-85737,10991187,-1627025,-103293,-13593484].getD i.val 0),
       (fun i => [5671289,-27543513,10390491,24516089,39924145,21664209,4150751,3621914,-1815638,-48515708].getD i.val 0),
       (fun i => [12384810,-21676481,9208015,20239463,30244462,29307674,31250352,30103823,32060126,-107133800].getD i.val 0),
       (fun i => [-8654414,20111103,508161,5449720,-3271659,2785131,-2545330,-1050368,269982,75103502].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid1_11 : cone1196 g_11 R_1 := by
    apply coneOf1196 100000000 (fun i => [29648887,0,62,0,0,0,0,0,47,675].getD i.val 0)
      [(fun i => [17808678,-11296683,-1034765,2931834,7530719,4421062,2011292,894696,375331,23254992].getD i.val 0),
       (fun i => [772029,113672,-7178,24718,-114928,-42396,-89972,-54592,11367,122922].getD i.val 0),
       (fun i => [-1004622,-458284,-17644,76231,336344,183403,-53481,-59245,15553,134021].getD i.val 0),
       (fun i => [173615,-155238,20909,-131804,227750,61983,-13366,-3236,-2394,47251].getD i.val 0),
       (fun i => [9503,-19573,33452,42693,-14111,7447,10590,-3309,-45,350671].getD i.val 0),
       (fun i => [-15906,-33680,3617,22325,12644,15343,-66108,19575,-334,44016].getD i.val 0),
       (fun i => [-593686,541237,7073,-262755,-272504,-214851,4825,41652,64913,2456287].getD i.val 0),
       (fun i => [-404588,219140,-142112,-105959,-110643,-84342,-86397,-56668,-89191,8692269].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid1_12 : cone1196 g_12 R_1 := by
    apply coneOf1196 1000000000000 (fun i => [134531226064,0,0,0,0,0,0,75770,397350,0].getD i.val 0)
      [(fun i => [728182613,-1129534418,-103579376,293057172,753042697,442054134,201007661,89379539,37429172,2332138292].getD i.val 0),
       (fun i => [-230562523,-31068329,-1440738,7945820,20803557,12271651,1305498,-796264,-194256,-9493358].getD i.val 0),
       (fun i => [-22340483,27606237,1869425,-8681645,-17203553,-11250382,11806945,10029421,-1502535,-5328380].getD i.val 0),
       (fun i => [257613,3175714,202460,-1130114,-1875137,-1442896,6927358,-1903377,11304,1480622].getD i.val 0),
       (fun i => [-2798345,20053831,-2599474,13725082,-28333986,-7951520,298749,103937,200251,-10504348].getD i.val 0),
       (fun i => [-49059270,56912473,303644,-24044471,-30607062,-22449988,-3508292,966096,6756933,244411552].getD i.val 0),
       (fun i => [-8358208,29012222,-13345738,-13111308,-14927225,-11255623,-8855392,-5325440,-9234805,851742684].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid1_13 : cone1196 g_13 R_1 := by
    apply coneOf1196 100000000 (fun i => [19281552,0,26,0,0,4,0,0,0,307].getD i.val 0)
      [(fun i => [12477816,-11293323,-1036490,2926793,7530987,4419534,2012528,894130,379185,23391857].getD i.val 0),
       (fun i => [-203245,231826,-3620,24072,-215414,-93719,71091,74714,-16682,-25053].getD i.val 0),
       (fun i => [-32037,133701,-16831,119594,-200640,-52293,-1955,-11855,5157,-55891].getD i.val 0),
       (fun i => [7962,-26529,34382,43784,-8986,10235,538,482,-249,360351].getD i.val 0),
       (fun i => [-765,45968,31,-4106,-36297,44934,645,-83,-8,79].getD i.val 0),
       (fun i => [-391212,-84308,-2778,16904,59795,32127,4860,-1178,302,-1975].getD i.val 0),
       (fun i => [-23,-61,-8,40,24,40,-193,44,4,43].getD i.val 0),
       (fun i => [-680543,675663,25076,-311780,-351782,-269286,46835,47410,82397,1971019].getD i.val 0),
       (fun i => [-314161,373388,-128907,-146638,-212948,-144960,-104168,-71821,-56792,8446321].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid1_14 : cone1196 g_14 R_1 := by
    apply coneOf1196 10000000000 (fun i => [1985603011,0,2598,0,0,0,0,7,4948,28557].getD i.val 0)
      [(fun i => [128190338,-112941432,-10363472,29283909,75310355,44200656,20110589,8934217,3767250,233740056].getD i.val 0),
       (fun i => [-1456,32066,1,2244,-29004,-14415,57464,-17641,543,-28372].getD i.val 0),
       (fun i => [87068,-254238,346982,451851,-109080,100500,11340,936,-2141,3651222].getD i.val 0),
       (fun i => [-5913842,-1626226,10713,-102399,1462702,640522,151294,22496,-14353,173337].getD i.val 0),
       (fun i => [-2369650,876132,-190935,1305078,-1690359,-342538,-167655,-23060,40184,-774866].getD i.val 0),
       (fun i => [-1792042,3375409,21831,-236240,-2712019,-1373472,1175824,883160,-158605,1435843].getD i.val 0),
       (fun i => [-6552232,5801037,248966,-2892560,-2865850,-2299831,-32604,269188,910477,17953420].getD i.val 0),
       (fun i => [-3600996,4020599,-1297343,-1521575,-2335105,-1565614,-982884,-765329,-519216,85327983].getD i.val 0)]
    unfold checks1196
    decide +kernel
  intro t
  fin_cases t
  · exact valid1_1
  · exact valid1_2
  · exact valid1_3
  · exact valid1_4
  · exact valid1_5
  · exact valid1_6
  · exact valid1_7
  · exact valid1_8
  · exact valid1_9
  · exact valid1_10
  · exact valid1_11
  · exact valid1_12
  · exact valid1_13
  · exact valid1_14
set_option maxHeartbeats 14000000 in
theorem matrixValid2 : cones1200 R_2 := by
  have valid2_1 : cone1196 g_1 R_2 := by
    apply coneOf1196 10000 (fun i => [30038507,136,5,0,175,186294,44,775,108,33230].getD i.val 0)
      [(fun i => [15671228,-11589251,-2826054,5232304,12592372,13338114,19614066,25663484,25653995,22172730].getD i.val 0),
       (fun i => [5237982,-4172496,2810579,-2857893,-17995412,6680657,5715329,6700281,7274778,-18196301].getD i.val 0),
       (fun i => [-5013,1776,9956,6333,37527,15662,5474,2934,-22378,-996].getD i.val 0),
       (fun i => [-979823,647373,-227141,-631557,-1225910,4391386,-1570191,11908,-1937082,4257529].getD i.val 0),
       (fun i => [-42447,31384,-6731,-2315,-55564,-8059,276487,-47412,-148487,32050].getD i.val 0),
       (fun i => [-59247,21806,46,-7446,9203,-20410,3160,203987,23854,-9247].getD i.val 0),
       (fun i => [-14502,12039,-622,-8642,37121,11512,18612,-35802,74352,-24384].getD i.val 0),
       (fun i => [58327,-43821,158026,-154374,-224984,-490332,112895,-153338,608218,2046677].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid2_2 : cone1196 g_2 R_2 := by
    apply coneOf1196 100 (fun i => [283098,0,0,0,0,0,0,0,0,0].getD i.val 0)
      [(fun i => [1485601,-1153573,-284850,526958,1283817,1325496,1956556,2559755,2558126,2233213].getD i.val 0),
       (fun i => [491705,-428234,278673,-279458,-1780136,690114,593841,684330,757983,-1803185].getD i.val 0),
       (fun i => [68019,15780,-419,-3290,3453,-3192,-25607,-30411,-33359,7433].getD i.val 0),
       (fun i => [-87384,76831,-11739,-46304,-55859,454782,-130564,-93304,-171526,355146].getD i.val 0),
       (fun i => [925,-10400,-3178,-39721,-125008,-87752,21763,74887,26317,294752].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid2_3 : cone1196 g_3 R_2 := by
    apply coneOf1196 100 (fun i => [133735,0,0,0,86,0,0,0,0,0].getD i.val 0)
      [(fun i => [231354,-1110556,-308525,549782,1437600,1264409,1894773,2487496,2479236,2382631].getD i.val 0),
       (fun i => [-2800,5255,3731,51517,153755,73801,-11250,-91668,-15166,-384821].getD i.val 0),
       (fun i => [-189437,-527881,252591,-230772,-1656627,806884,763675,904994,979693,-1602463].getD i.val 0),
       (fun i => [-2639,-2403,3520,-7977,39467,206,2740,7991,3401,1682].getD i.val 0),
       (fun i => [7425,93341,-9902,-33142,-10165,438622,-157244,-141398,-206370,240312].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid2_4 : cone1196 g_4 R_2 := by
    apply coneOf1196 10000 (fun i => [13100620,0,0,0,9987,0,0,0,0,0].getD i.val 0)
      [(fun i => [-1882247,-11119793,-3076395,5480120,14213496,12690489,18967674,24913292,24817816,23835204].getD i.val 0),
       (fun i => [-136275,57220,47748,324466,1497151,777692,-123879,-745395,-167117,-2973579].getD i.val 0),
       (fun i => [1145532,-5246051,2538037,-2327961,-16671031,7986473,7583961,8995665,9728635,-16035034].getD i.val 0),
       (fun i => [109201,-96926,110460,-255720,1137113,-128545,124103,326348,156984,171750].getD i.val 0),
       (fun i => [188617,929572,-60172,-533673,88323,4395430,-1581464,-1154884,-2077370,3310667].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid2_5 : cone1196 g_5 R_2 := by
    apply coneOf1196 100 (fun i => [148949,0,0,0,224,0,0,0,0,706].getD i.val 0)
      [(fun i => [-3160,-632,5309,3814,11961,2002,-393,-6183,-1217,5781].getD i.val 0),
       (fun i => [-395112,-1105033,-311513,549937,1440310,1254417,1886221,2477366,2468158,2401750].getD i.val 0),
       (fun i => [6983,-17774,12630,-43917,-23022,-66452,25246,39004,34164,296770].getD i.val 0),
       (fun i => [418184,-539530,249700,-222001,-1642301,819047,786050,932833,1008865,-1564157].getD i.val 0),
       (fun i => [18480,-85340,6667,57750,-46098,-445946,147981,148281,193555,-270646].getD i.val 0),
       (fun i => [59611,17867,-2046,51755,-228041,6348,-26985,-54508,-37427,177098].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid2_6 : cone1196 g_6 R_2 := by
    apply coneOf1196 1 (fun i => [1303,0,0,0,1,0,0,0,0,0].getD i.val 0)
      [(fun i => [-41,-178,1204,814,1915,302,-86,-1699,-199,3349].getD i.val 0),
       (fun i => [-9471,-111485,-30685,54628,141150,126819,190070,249470,248669,237787].getD i.val 0),
       (fun i => [64,-1085,652,-3651,19313,631,1525,3421,1990,-9062].getD i.val 0),
       (fun i => [-9939,-51805,25512,-23354,-167478,80289,74904,88540,96050,-161261].getD i.val 0),
       (fun i => [13215,-9182,1256,4888,-178,-43529,15622,15155,20429,-28670].getD i.val 0),
       (fun i => [2167,-1604,517,-5390,-6391,-7058,2566,5654,3411,32983].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid2_7 : cone1196 g_7 R_2 := by
    apply coneOf1196 10000 (fun i => [12865749,594,11,99,25635,9,992,904,905,116].getD i.val 0)
      [(fun i => [74055,865288,-142862,-547448,827423,4456627,-1430582,-1450011,-1884529,1663541].getD i.val 0),
       (fun i => [1081578,11149309,3071667,-5464118,-14158469,-12642019,-18999261,-24934476,-24860640,-23738968].getD i.val 0),
       (fun i => [4468,164362,-117802,369190,-1535368,223165,-229097,-335959,-293920,-28832].getD i.val 0),
       (fun i => [7211,1600,124950,107788,112292,63757,-34045,-173110,-58443,390152].getD i.val 0),
       (fun i => [-203023,-5198699,2545147,-2343117,-16668054,8047242,7520955,8896480,9647446,-16212282].getD i.val 0),
       (fun i => [-6572,-70025,935,-417216,-1655204,-528630,118254,286400,158984,4028484].getD i.val 0),
       (fun i => [8570,114110,5186,2668,302,1083,-183355,152933,339630,144].getD i.val 0),
       (fun i => [-2555,-26174,-6156,-6646,-4,3058,44673,-375936,259929,85].getD i.val 0),
       (fun i => [142165,-216153,-4383,928,412,-3081,-356341,538,3657,2149].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid2_8 : cone1196 g_8 R_2 := by
    apply coneOf1196 10000 (fun i => [12886910,449,11,32,79662,9,16202,3078,992,1040].getD i.val 0)
      [(fun i => [35661,884000,-114363,-110285,1223728,4490778,-1464311,-1680322,-1940302,-538413].getD i.val 0),
       (fun i => [1187175,11142761,3071275,-5490780,-14112000,-12659384,-18991087,-24907780,-24846358,-23648873].getD i.val 0),
       (fun i => [-7139,89434,-38180,130801,-538182,28354,87595,-115692,-172870,-15767].getD i.val 0),
       (fun i => [49515,38774,157773,96326,111871,51771,225315,-316000,-158745,691946].getD i.val 0),
       (fun i => [-13951,-5208443,2544909,-2329748,-16742876,8018495,7534065,8909075,9670079,-16258050].getD i.val 0),
       (fun i => [-150194,132997,14512,-660,33508,-4515,44229,533241,-289753,7047].getD i.val 0),
       (fun i => [54885,-185704,-4672,0,0,-3821,0,37670,-440732,0].getD i.val 0),
       (fun i => [-3439,-19220,6178,15473,-11080,1678,-121813,49996,37918,2046].getD i.val 0),
       (fun i => [-66337,-19869,-117964,-594082,-1961816,216220,-720268,368920,92827,4593268].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid2_9 : cone1196 g_9 R_2 := by
    apply coneOf1196 100 (fun i => [128666,0,0,242,217,0,131,208,0,2037].getD i.val 0)
      [(fun i => [108663,1114841,305993,-549422,-1410495,-1269520,-1899394,-2492500,-2486523,-2340529].getD i.val 0),
       (fun i => [-128,-3076,1684,-6682,43383,-324,4527,4849,5806,-25595].getD i.val 0),
       (fun i => [-19034,-518529,253924,-235492,-1685611,797353,753461,892303,962863,-1619781].getD i.val 0),
       (fun i => [-9200,-89422,9967,15451,-72073,-447308,153472,158841,202420,-48980].getD i.val 0),
       (fun i => [-1541,4059,-24551,3396,-22439,232,1086,9229,2852,-172300].getD i.val 0),
       (fun i => [-576,-6602,-435,14,-80,812,10952,-45284,14311,-28].getD i.val 0),
       (fun i => [-2801,-6534,-28482,-76693,-68029,-13983,20028,32242,27878,196986].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid2_10 : cone1196 g_10 R_2 := by
    apply coneOf1196 100 (fun i => [134454,0,0,8232,23205,12286,6653,7657,61174,0].getD i.val 0)
      [(fun i => [-18189,-6651,-17805,136546,-569030,9807,-23838,-31515,-344148,157978].getD i.val 0),
       (fun i => [-204826,-1103229,-258625,562442,1278407,1325159,1961021,2559846,2449846,1951293].getD i.val 0),
       (fun i => [-17178,109041,-19367,-11810,-42989,297242,-193653,-227373,169300,130024].getD i.val 0),
       (fun i => [211452,-422265,274043,-205895,-1637693,811298,617782,694482,988964,-1756569].getD i.val 0),
       (fun i => [-2500,67065,-2930,-5099,-19518,-1638,105387,18102,-1611,10345].getD i.val 0),
       (fun i => [-472,22886,-567,-1646,-7386,-1462,-56199,130651,-1178,241].getD i.val 0),
       (fun i => [-7905,66221,-7646,39378,-242184,-334761,-125947,-158681,939540,57070].getD i.val 0),
       (fun i => [-133928,-322933,-127615,-333555,-711866,-148663,85188,148522,-108686,1209629].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid2_11 : cone1196 g_11 R_2 := by
    apply coneOf1196 1 (fun i => [3679,0,0,0,0,0,0,0,0,0].getD i.val 0)
      [(fun i => [184096,-117160,-27161,51409,120244,135525,198076,258625,258921,214278].getD i.val 0),
       (fun i => [61531,-37408,29159,-30285,-183530,62805,50205,56330,63800,-190967].getD i.val 0),
       (fun i => [-10634,6616,-1179,-5175,-8105,45768,-11324,-6791,-14891,39597].getD i.val 0),
       (fun i => [-15493,-5756,-27,-2248,-11618,-7293,9574,15119,12498,20206].getD i.val 0),
       (fun i => [6368,1359,-206,-1886,-4279,-4200,-2068,-601,-2670,12485].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid2_12 : cone1196 g_12 R_2 := by
    apply coneOf1196 1 (fun i => [1882,0,0,0,0,0,0,0,0,0].getD i.val 0)
      [(fun i => [88184,-112538,-30142,54396,139328,127709,191643,251219,250702,233503].getD i.val 0),
       (fun i => [21909,-49902,26059,-24538,-169475,76780,71422,84015,91544,-166801].getD i.val 0),
       (fun i => [16090,3752,-187,-1934,-2575,7410,-6177,-5393,-8120,10206].getD i.val 0),
       (fun i => [-30699,5913,-1224,-3057,-2115,46029,-10107,-6279,-13370,29563].getD i.val 0),
       (fun i => [-3084,-1466,-348,-4527,-14609,-9941,2934,10243,3587,34709].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid2_13 : cone1196 g_13 R_2 := by
    apply coneOf1196 1 (fun i => [2645,0,0,0,0,0,0,0,0,0].getD i.val 0)
      [(fun i => [136508,-115236,-28551,52748,128775,132503,195447,255746,255573,223794].getD i.val 0),
       (fun i => [52196,-43056,27802,-27831,-177715,69341,59776,68938,76325,-179793].getD i.val 0),
       (fun i => [-7386,7997,-1128,-4581,-5272,45090,-13584,-10082,-17849,34331].getD i.val 0),
       (fun i => [-11911,-2633,92,279,-1475,441,4269,5331,5559,66].getD i.val 0),
       (fun i => [1507,-723,-339,-4134,-12716,-8867,1553,7094,1972,30499].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid2_14 : cone1196 g_14 R_2 := by
    apply coneOf1196 1 (fun i => [2761,0,0,0,0,0,0,0,0,0].getD i.val 0)
      [(fun i => [143743,-115237,-28543,52705,128623,132577,195440,255778,255560,223950].getD i.val 0),
       (fun i => [49832,-42984,27809,-27894,-177867,69402,59648,68817,76140,-179582].getD i.val 0),
       (fun i => [12014,2808,16,538,3915,780,-4654,-6918,-6013,-6717].getD i.val 0),
       (fun i => [-5436,8388,-1169,-4701,-5262,44692,-14180,-10626,-18644,35183].getD i.val 0),
       (fun i => [7329,559,-341,-4095,-11563,-9258,-473,4295,-748,28825].getD i.val 0)]
    unfold checks1196
    decide +kernel
  intro t
  fin_cases t
  · exact valid2_1
  · exact valid2_2
  · exact valid2_3
  · exact valid2_4
  · exact valid2_5
  · exact valid2_6
  · exact valid2_7
  · exact valid2_8
  · exact valid2_9
  · exact valid2_10
  · exact valid2_11
  · exact valid2_12
  · exact valid2_13
  · exact valid2_14
set_option maxHeartbeats 14000000 in
theorem matrixValid3 : cones1200 R_3 := by
  have valid3_1 : cone1196 g_1 R_3 := by
    apply coneOf1196 100 (fun i => [183118,0,0,2,0,47,0,182,63,166].getD i.val 0)
      [(fun i => [1130807,-640352,-577870,537476,1207505,1679987,2088294,2398999,2415668,2401964].getD i.val 0),
       (fun i => [24000,9830,-1847,-221,701,-3033,-18306,-2827,3698,978].getD i.val 0),
       (fun i => [443658,-407941,720970,-33898,-438554,-867784,-93379,442782,351966,435588].getD i.val 0),
       (fun i => [-2422,1088,9767,713,-691,30477,-15425,-2324,6455,764].getD i.val 0),
       (fun i => [7376,-23243,49856,-106856,322071,-30906,-29459,-29666,11003,16217].getD i.val 0),
       (fun i => [15011,-4933,-19146,-33136,-54197,51245,38126,47669,26513,-15678].getD i.val 0),
       (fun i => [-8730,6799,1609,181,2759,-7300,-16629,73980,-11923,-628].getD i.val 0),
       (fun i => [-2196,1311,-504,-819,-1566,-1044,-2035,-2807,-1101,20899].getD i.val 0),
       (fun i => [4950,-2239,505,243,473,6786,4034,1286,-34179,3486].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid3_2 : cone1196 g_2 R_3 := by
    apply coneOf1196 100 (fun i => [174678,0,0,3,0,49,0,171,67,144].getD i.val 0)
      [(fun i => [1077665,-636908,-583895,537850,1210755,1687051,2088780,2395166,2412288,2398073].getD i.val 0),
       (fun i => [5,2230,9372,734,-439,29117,-17325,-1384,6084,1231].getD i.val 0),
       (fun i => [398322,-412935,715959,-29202,-429403,-853981,-76460,462186,371159,454930].getD i.val 0),
       (fun i => [-105529,-16534,13920,10715,10816,-10180,15783,29459,31446,42208].getD i.val 0),
       (fun i => [-2055,-25138,51014,-106283,322077,-31509,-27416,-25909,14498,20020].getD i.val 0),
       (fun i => [-12911,-9411,-15413,-31573,-53017,50780,42602,57696,37496,-2775].getD i.val 0),
       (fun i => [27,699,-235,-250,-410,-524,-1145,-132,-1289,6681].getD i.val 0),
       (fun i => [-28,4800,-1284,-356,-350,-9210,-8400,-1541,37162,-1861].getD i.val 0),
       (fun i => [200,-6676,-618,-567,-3521,7492,15070,-64126,14212,11878].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid3_3 : cone1196 g_3 R_3 := by
    apply coneOf1196 100 (fun i => [116056,0,0,0,0,0,0,56,10,32].getD i.val 0)
      [(fun i => [-26171,2553,-6391,247,-654,8974,3248,170,-558,79].getD i.val 0),
       (fun i => [426737,-606472,-632451,538784,1237313,1742481,2089354,2357170,2380439,2360535].getD i.val 0),
       (fun i => [477001,456980,-673972,-7470,339689,734702,-69358,-627995,-539467,-622378].getD i.val 0),
       (fun i => [11401,-9076,-14368,-33048,-53920,48122,40558,53409,37531,-14179].getD i.val 0),
       (fun i => [37736,20798,-42149,105486,-328364,22095,25046,30297,-12357,-17399].getD i.val 0),
       (fun i => [-281,7041,460,881,4665,-9458,-15675,76922,-17098,-21532].getD i.val 0),
       (fun i => [-98,6287,-213,-303,-451,-6932,-12987,-1132,43391,98].getD i.val 0),
       (fun i => [156,744,-188,-305,-481,-429,-1301,599,-1823,7069].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid3_4 : cone1196 g_4 R_3 := by
    apply coneOf1196 1 (fun i => [933,0,0,0,0,0,31,0,18,51].getD i.val 0)
      [(fun i => [4061,21,-35,335,6,-120,-4,244,-165,91].getD i.val 0),
       (fun i => [-4199,2452,-4881,10489,-32438,1334,10604,2684,-5568,-5099].getD i.val 0),
       (fun i => [-21568,-61593,-61758,53910,123020,172685,205130,237014,237326,231779].getD i.val 0),
       (fun i => [-133,44358,-68718,332,36913,77202,-2973,-57780,-48505,-57165].getD i.val 0),
       (fun i => [1094,-688,-1296,-2926,-4448,4801,4933,6891,-674,-708].getD i.val 0),
       (fun i => [48,659,-130,-122,-400,-525,-1199,761,3303,807].getD i.val 0),
       (fun i => [203,-585,-53,-171,-532,929,1581,-5747,3296,-441].getD i.val 0),
       (fun i => [46,379,-232,-237,-652,83,-320,-2526,-2996,8822].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid3_5 : cone1196 g_5 R_3 := by
    apply coneOf1196 10000 (fun i => [9876884,0,0,0,0,0,0,455,129,258].getD i.val 0)
      [(fun i => [-2113,68894,-6352,-10667,7606,-65508,-137255,645345,-158974,-33831].getD i.val 0),
       (fun i => [-3422466,-6150081,-6194488,5383776,12320872,17282866,20901297,23686406,23901840,23713553].getD i.val 0),
       (fun i => [-1022631,4451511,-6849884,11908,3681472,7662098,-307557,-5851749,-4947246,-5784554].getD i.val 0),
       (fun i => [146911,-75402,-185826,-347987,-528879,536422,428238,297350,372555,199942].getD i.val 0),
       (fun i => [880397,251685,-554745,1073137,-3169431,441656,327295,310291,-96284,-159575].getD i.val 0),
       (fun i => [-1623,13922,4136,2460,5843,-24734,-35187,45796,372779,-326646].getD i.val 0),
       (fun i => [3085,73984,-6368,-6351,-11106,-72655,-147326,-62901,238347,324324].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid3_6 : cone1196 g_6 R_3 := by
    apply coneOf1196 10000 (fun i => [10056284,0,0,10,0,1103,0,1017,531,924].getD i.val 0)
      [(fun i => [11878,40308,-10405,-8911,9458,-55557,-71394,586306,-93627,-218137].getD i.val 0),
       (fun i => [-3707881,-6137385,-6216593,5386506,12320203,17305160,20900312,23672662,23887273,23690762].getD i.val 0),
       (fun i => [-1630443,4469574,-6836845,2839,3626046,7615944,-366333,-5916847,-5015199,-5854419].getD i.val 0),
       (fun i => [74413,-243228,491485,-1059060,3229893,-348154,-256321,-268397,142270,196918].getD i.val 0),
       (fun i => [67794,-30695,-111978,-6076,4629,-316842,215152,-45150,54834,-107002].getD i.val 0),
       (fun i => [11442,60519,943,-2418,-3888,-53537,-128845,-11177,433074,-16531].getD i.val 0),
       (fun i => [107415,71467,180753,349234,585044,-501648,-413460,-270887,-349968,-274868].getD i.val 0),
       (fun i => [29896,64795,-36961,-8222,-5787,-139795,-86855,76326,-139859,511735].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid3_7 : cone1196 g_7 R_3 := by
    apply coneOf1196 100 (fun i => [98645,0,0,3,0,424,0,18,0,14].getD i.val 0)
      [(fun i => [-2452,2066,-13564,-5113,-2827,-38457,14010,17580,8983,10364].getD i.val 0),
       (fun i => [-365845,-616871,-616754,538291,1230562,1724776,2090379,2370915,2392005,2372918].getD i.val 0),
       (fun i => [3413,7456,2744,312,1109,3156,-19500,36883,-23772,30551].getD i.val 0),
       (fun i => [6191,-26835,59917,-107978,313485,11060,-35388,-25882,9724,16503].getD i.val 0),
       (fun i => [-4620,-6471,-7645,-33896,-66712,97855,26396,32702,26322,25421].getD i.val 0),
       (fun i => [-3974,-442345,687389,-2433,-374268,-775255,22651,575840,485083,569287].getD i.val 0),
       (fun i => [41,742,-944,-163,-1614,-1873,-234,-44310,-1032,51742].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid3_8 : cone1196 g_8 R_3 := by
    apply coneOf1196 100 (fun i => [98429,0,0,2,0,373,342,0,0,0].getD i.val 0)
      [(fun i => [-7364,-4931,-25280,-27346,-45197,26220,-19888,49707,41281,39308].getD i.val 0),
       (fun i => [-351481,-617745,-614322,539079,1228933,1725381,2091784,2372315,2393909,2374572].getD i.val 0),
       (fun i => [3775,-25344,49831,-105875,321981,-31114,-36423,-25498,16526,22318].getD i.val 0),
       (fun i => [838,-2325,11205,335,-2127,44652,-17752,-5655,-5714,-4602].getD i.val 0),
       (fun i => [-84243,-440548,689822,-5648,-375615,-777681,16722,568530,477953,562101].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid3_9 : cone1196 g_9 R_3 := by
    apply coneOf1196 100 (fun i => [96413,0,0,308,713,373,627,36,0,0].getD i.val 0)
      [(fun i => [-307632,-617397,-614632,540288,1228079,1724648,2091187,2372361,2392587,2373137].getD i.val 0),
       (fun i => [585,-3511,13193,-14,-23,46238,-5152,-27144,-4554,-3266].getD i.val 0),
       (fun i => [623,19703,-46071,105385,-327173,61745,18171,-9835,-4845,-9840].getD i.val 0),
       (fun i => [-61953,-441546,689103,-6160,-374936,-773434,19674,568841,481867,565916].getD i.val 0),
       (fun i => [-805,-1161,-2783,-34,-8,6490,-39627,18943,6259,6114].getD i.val 0),
       (fun i => [-4916,-9130,-11760,277,450,-17573,-17787,-84239,38233,37878].getD i.val 0),
       (fun i => [-9012,-9336,-40560,-65906,-105875,78652,70676,60344,70097,67480].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid3_10 : cone1196 g_10 R_3 := by
    apply coneOf1196 100 (fun i => [95053,0,0,769,969,348,834,48,29,0].getD i.val 0)
      [(fun i => [-269864,-617214,-614611,540850,1225203,1724698,2091269,2372632,2392964,2374592].getD i.val 0),
       (fun i => [-3707,-26019,41291,-140783,341651,-46792,371,32086,27697,32623].getD i.val 0),
       (fun i => [4384,9982,10191,-357,-744,11098,20514,90014,-38974,-38580].getD i.val 0),
       (fun i => [-64122,-441105,689499,-3079,-376477,-774739,18556,567252,480282,564205].getD i.val 0),
       (fun i => [-1074,1272,-13056,-56,-103,-30431,-31005,33621,10726,9456].getD i.val 0),
       (fun i => [-388,-3250,5812,-34,-66,39050,-51056,9728,2759,3419].getD i.val 0),
       (fun i => [-6489,-7130,-36787,-49259,-110136,70951,61258,48444,60135,57102].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid3_11 : cone1196 g_11 R_3 := by
    apply coneOf1196 100 (fun i => [217123,0,0,8,0,72,0,241,91,199].getD i.val 0)
      [(fun i => [1264552,-653793,-553095,535746,1193052,1649827,2083661,2412534,2425749,2415207].getD i.val 0),
       (fun i => [43,-678,8014,728,-402,27782,-9347,-1896,-12111,1729].getD i.val 0),
       (fun i => [636494,-385952,740360,-52992,-476250,-924244,-164540,361043,269888,354264].getD i.val 0),
       (fun i => [-72911,-19475,14459,-1701,-864,-3429,21700,40271,37865,36776].getD i.val 0),
       (fun i => [27445,-17357,44961,-107753,322343,-25683,-35482,-40357,-111,5251].getD i.val 0),
       (fun i => [11306,-3348,-19386,-32593,-54054,51324,35124,48483,30300,-10404].getD i.val 0),
       (fun i => [-279,6123,976,569,3223,-5623,-14365,59075,-15587,-8665].getD i.val 0),
       (fun i => [-50,6332,2892,35,-419,3049,-17250,-1556,39962,1219].getD i.val 0),
       (fun i => [34,1639,-634,-602,-1012,-1370,-2573,-987,-4309,17728].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid3_12 : cone1196 g_12 R_3 := by
    apply coneOf1196 1 (fun i => [1379,0,0,0,0,0,0,1,0,1].getD i.val 0)
      [(fun i => [-46484,2681,-9054,2094,210,13257,6526,5627,2381,1172].getD i.val 0),
       (fun i => [-600,836,1515,3082,5236,-4866,-3997,-4461,-3495,1316].getD i.val 0),
       (fun i => [64346,-60718,-63076,53848,123779,174006,208805,235602,238038,236076].getD i.val 0),
       (fun i => [-103,-640,-46,-44,-351,843,1427,-7211,1582,2001].getD i.val 0),
       (fun i => [0,158,1002,87,-26,3170,-1681,-12,78,8].getD i.val 0),
       (fun i => [-33311,-45521,66964,871,-34434,-72867,7216,63140,53937,62124].getD i.val 0),
       (fun i => [-4181,-2260,4270,-10547,32183,-1937,-2140,-1933,1654,2052].getD i.val 0),
       (fun i => [0,567,-31,-28,-36,-687,-1154,-98,4091,-152].getD i.val 0),
       (fun i => [5,84,-24,-33,-53,-46,-143,60,-166,750].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid3_13 : cone1196 g_13 R_3 := by
    apply coneOf1196 100 (fun i => [158560,0,0,2,0,44,0,153,60,130].getD i.val 0)
      [(fun i => [949776,-633174,-590245,537726,1214916,1694664,2089301,2391124,2408796,2393835].getD i.val 0),
       (fun i => [16,1910,9560,798,-338,29951,-16904,-597,3362,675].getD i.val 0),
       (fun i => [369453,-418474,710695,-25272,-417606,-838759,-58072,483799,392333,475867].getD i.val 0),
       (fun i => [-157932,-23742,24113,17349,34664,-22971,16411,13472,40599,54525].getD i.val 0),
       (fun i => [22880,-21174,48140,-107782,321087,-30206,-31842,-33427,6573,11285].getD i.val 0),
       (fun i => [-20881,-10979,-13106,-28910,-47530,47545,42594,48483,39264,-2768].getD i.val 0),
       (fun i => [-2066,6201,552,400,3466,-7677,-13973,68549,-14840,-14292].getD i.val 0),
       (fun i => [18,-187,58,70,114,124,314,-39,331,-1763].getD i.val 0),
       (fun i => [-26,5062,-785,-309,-326,-7862,-9628,-952,38030,-2131].getD i.val 0)]
    unfold checks1196
    decide +kernel
  have valid3_14 : cone1196 g_14 R_3 := by
    apply coneOf1196 100 (fun i => [161573,0,0,2,0,47,0,163,64,138].getD i.val 0)
      [(fun i => [968757,-634443,-588108,537630,1213652,1692172,2089158,2392665,2410014,2395285].getD i.val 0),
       (fun i => [25,1926,9470,779,-366,29672,-16818,-918,3834,756].getD i.val 0),
       (fun i => [389958,-416588,712452,-26976,-421239,-843751,-64284,476830,385161,468732].getD i.val 0),
       (fun i => [-147081,-22691,25550,19939,37679,-27752,12136,6103,36360,52168].getD i.val 0),
       (fun i => [22298,-21090,47965,-107765,321099,-30073,-31838,-33535,6541,11355].getD i.val 0),
       (fun i => [-25408,-11969,-11798,-27529,-45317,45619,42852,44829,40423,-440].getD i.val 0),
       (fun i => [-2373,5712,621,271,3084,-6739,-13021,65088,-12974,-14357].getD i.val 0),
       (fun i => [-22,4956,-860,-315,-338,-7988,-9301,-1229,37629,-2070].getD i.val 0)]
    unfold checks1196
    decide +kernel
  intro t
  fin_cases t
  · exact valid3_1
  · exact valid3_2
  · exact valid3_3
  · exact valid3_4
  · exact valid3_5
  · exact valid3_6
  · exact valid3_7
  · exact valid3_8
  · exact valid3_9
  · exact valid3_10
  · exact valid3_11
  · exact valid3_12
  · exact valid3_13
  · exact valid3_14
theorem valid1200 (m : Fin 4) : cones1200 (matrix1200 m) := by
  fin_cases m
  · exact matrixValid0
  · exact matrixValid1
  · exact matrixValid2
  · exact matrixValid3
end Gap

open Finset
namespace Gap

def clip1201 (j : ℕ) : IX := ⟨min (j-1) 9,by omega⟩
def mass1201 (j : ℕ) := if 10 < j then 2*j else j
def charge1201 (t : Fin 14) (j : ℕ) : ℤ :=
  (mass1201 j : ℤ) * test1200 t (clip1201 j)

def covers1201 (j : ℕ) : Prop :=
  let b := big953 j
  let p := pair953 j
  let u := extra953 j
  let w := wt944 j
  let m := middle953 j
  let q := charge1201
  7938000*(3*(b+2*p:ℤ)-2*j) ≤ 2*q 10 j ∧
  7938000*(2*(b+p:ℤ)-j) ≤ q 11 j ∧
  7938000*(250*(w:ℤ)-500*j-17*p) ≤ 500*q 0 j ∧
  7938000*(50*(b:ℤ)+56*p+100*w+50*u-225*j) ≤ 225*q 1 j ∧
  7938000*(10*(b:ℤ)+11*p+10*w+10*m-25*j) ≤ 25*q 12 j ∧
  7938000*(2*(b:ℤ)+2*p+3*w+m+2*u-7*j) ≤ 7*q 13 j ∧
  7938000*((tri944 j:ℤ)-6*j) ≤ 6*q 2 j ∧
  ∀ k : Fin 11, 4 ≤ k.val → 7938000*((stage953 k.val j:ℤ)-j) ≤ q ⟨k.val-1,by omega⟩ j

set_option maxHeartbeats 1500000 in
lemma chargeBound1201 (j : ℕ) : covers1201 j := by
  by_cases small : j ≤ 10
  · have h : ∀ i : Fin 11, covers1201 i.val := by
      unfold covers1201
      decide +kernel
    exact h ⟨j,by omega⟩
  have eq : clip1201 j = 9 := Fin.ext (by simp [clip1201];omega)
  simp only [covers1201,charge1201,eq,mass1201,if_pos (show 10 < j by omega)]
  simp [big953,pair953,extra953,middle953,wt944,tri944,
    show 3 ≤ j by omega,show 6 ≤ j by omega,show 10 ≤ j by omega,show ¬ j ≤ 9 by omega,
    show j ≠ 2 by omega,show j ≠ 5 by omega,show j ≠ 8 by omega,show j ≠ 9 by omega,
    show ¬j ≤ 1 by omega,show ¬j ≤ 2 by omega,show ¬j < 6 by omega]
  norm_num [test1200,g_1,g_2,g_3,g_11,g_12,g_13,g_14,List.getD]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro k hk
  fin_cases k <;> norm_num [stage953,test1200,g_4,g_5,g_6,g_7,g_8,g_9,g_10,List.getD] at * <;>
    split_ifs <;> omega

end Gap

open Finset
namespace Gap

lemma budget1202 {n : ℕ} (f : Fin n → ℕ) (total : (∑ x, f x)=n)
    (low : ∀ t, (∑ x, charge1201 t (f x)) < 0)
    (high : ∀ k > 10, (∑ x, stage953 k (f x)) < n) : budget953 f := by
  have a := fun x => chargeBound1201 (f x)
  unfold budget953
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := sum_le_sum (s:=univ) fun x _ => (a x).1
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low 10
    omega
  · have h := sum_le_sum (s:=univ) fun x _ => (a x).2.1
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low 11
    omega
  · have h := sum_le_sum (s:=univ) fun x _ => (a x).2.2.1
    simp only [sum_sub_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low 0
    omega
  · have h := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.1
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low 1
    omega
  · have h := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.2.1
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low 12
    omega
  · have h := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.2.2.1
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low 13
    omega
  · have h := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.2.2.2.1
    simp only [sum_sub_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low 2
    omega
  · intro k hk
    by_cases b : 10 < k
    · exact high k b
    have h := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.2.2.2.2 ⟨k,by omega⟩ hk
    simp only [sum_sub_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low ⟨k-1,by omega⟩
    omega

end Gap

open Finset
namespace Gap

variable {n : ℕ}

noncomputable def hist1203 (f : Fin n → ℕ) (i : IX) : ℝ :=
  ∑ x, if clip1201 (f x)=i then (mass1201 (f x):ℝ) else 0

lemma count1203 (f : Fin n → ℕ) (g : IX → ℝ) :
    (∑ i, hist1203 f i * g i) = ∑ x, (mass1201 (f x):ℝ) * g (clip1201 (f x)) := by
  simp only [hist1203,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

noncomputable def aug1203 (M : Mat1195) : Score1181 := fun i j =>
  (mass1201 i : ℝ) * mass1201 j * M (clip1201 i) (clip1201 j)

lemma test1203 (f : Fin n → ℕ) (M : Mat1195) (c : cones1200 M)
    (t : Fin 14) (no : 0 ≤ ∑ x, charge1201 t (f x)) :
    0 ≤ ∑ x, ∑ y, aug1203 M (f x) (f y) := by
  have pos (i) : 0 ≤ hist1203 f i :=
    sum_nonneg fun x _ => by split <;> positivity
  have h : 0 ≤ dot1195 (hist1203 f) (test1200 t) := by
    unfold dot1195
    rw [count1203]
    unfold charge1201 at no
    exact_mod_cast no
  have z := c t _ pos h
  simp only [form1195,mul_assoc,← mul_sum] at z
  rw [count1203] at z
  simp_rw [count1203] at z
  simpa only [aug1203,mul_assoc,mul_sum] using z

end Gap

open Finset
namespace Gap

noncomputable def fee1204 (A : ℝ) := A * (143/39916800:ℝ)
noncomputable def score1204 (M : Mat1195) : Score1181 := fun i j =>
  if 10 < i ∨ 10 < j then 0 else (i:ℝ) * j * M (clip1201 i) (clip1201 j)

lemma tail1204 (i : ℕ) (A : ℝ) (ha : 0 ≤ A) (hi : 10 < i) :
    4*i*A ≤ fee1204 A * falling482 11 i / 2 := by
  have t := tail482 i
  rw [if_pos hi] at t
  have u : (11:ℝ) ≤ i := by exact_mod_cast hi
  have w : 8*(i:ℝ) ≤ 143/39916800 * falling482 11 i := by nlinarith
  unfold fee1204
  linarith [mul_le_mul_of_nonneg_right w ha]

lemma error1204 (M : Mat1195) (A : ℝ) (ha : 0 ≤ A)
    (bound : ∀ i j, |(M i j:ℝ)| ≤ A) (i j : ℕ) :
    aug1203 M i j ≤ score1204 M i j +
      fee1204 A * falling482 11 i / 2 * j + fee1204 A * falling482 11 j / 2 * i := by
  have hp (k) : 0 ≤ fee1204 A * falling482 11 k / 2 := by
    unfold fee1204 falling482
    positivity
  have mass (k) : (mass1201 k:ℝ) ≤ 2*k := by
    unfold mass1201
    split <;> push_cast <;> linarith [Nat.cast_nonneg (α:=ℝ) k]
  have z : aug1203 M i j ≤ 2*i*(2*j)*A := by
    unfold aug1203
    exact (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (bound _ _))
      (by positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (mass i) (mass j) (by positivity) (by positivity)) ha)
  unfold score1204
  split
  next b =>
    rcases b with h|h
    · linarith [mul_le_mul_of_nonneg_right (tail1204 i A ha h) (Nat.cast_nonneg (α:=ℝ) j),
        mul_nonneg (hp j) (Nat.cast_nonneg (α:=ℝ) i)]
    · linarith [mul_le_mul_of_nonneg_right (tail1204 j A ha h) (Nat.cast_nonneg (α:=ℝ) i),
        mul_nonneg (hp i) (Nat.cast_nonneg (α:=ℝ) j)]
  next b =>
    simp only [aug1203,mass1201,if_neg (not_or.mp b).1,if_neg (not_or.mp b).2]
    exact (le_add_of_nonneg_right (mul_nonneg (hp i) (by positivity))).trans
      (le_add_of_nonneg_right (mul_nonneg (hp j) (by positivity)))

end Gap

open Finset
namespace Gap

variable {n : ℕ} [NeZero n]

lemma translate1205 (f : Fin n → ℕ) (F : Score1181) (h : ℝ) :
    pair1182 f (fun _ x y => F x y + h*falling482 11 x) =
    (∑ x, ∑ y, F (f x) (f y)) + (∑ x, h*falling482 11 (f x)) * n := by
  unfold pair1182
  rw [sum_comm]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  rw [mul_comm (n:ℝ)]
  congr 1
  exact sum_congr rfl fun x _ => Equiv.sum_comp (Equiv.addLeft x) fun y => F (f x) (f y)

lemma paid1205 (f : Fin n → ℕ) (total : (∑ x, f x)=n)
    (M : Mat1195) (A : ℝ) (ha : 0 ≤ A) (bound : ∀ i j, |(M i j:ℝ)| ≤ A)
    (good : 0 ≤ ∑ x, ∑ y, aug1203 M (f x) (f y)) :
    0 ≤ pair1182 f (fun _ x y => score1204 M x y + fee1204 A*falling482 11 x) := by
  rw [translate1205]
  have z := good.trans (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    error1204 M A ha bound (f x) (f y))
  simp only [sum_add_distrib,← sum_mul,← mul_sum,← Nat.cast_sum,total,div_eq_mul_inv] at z ⊢
  linarith

end Gap

open Finset
namespace Gap

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma bad1206 (f : Fin n → ℕ) (k : ℕ) (hk : 10 < k)
    (miss : n ≤ ∑ x, stage953 k (f x)) (A : ℝ) (ha : 0 ≤ A) :
    A*n ≤ ∑ x, fee1204 A*falling482 11 (f x) := by
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr miss) ha).trans ?_
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  unfold fee1204
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  refine le_trans ?_ (tail482 _)
  unfold stage953
  split
  next b =>
    rw [if_pos (hk.trans_le b)]
    have t : k*f x-(if f x=k then 2 else 0) ≤ f x*(f x+2) :=
      (Nat.sub_le _ _).trans (Nat.mul_le_mul b (by omega))
    exact_mod_cast t
  next =>
    split <;> simp
    positivity

lemma coarse1206 (f : Fin n → ℕ) (total : (∑ x, f x)=n)
    (M : Mat1195) (A : ℝ) (ha : 0 ≤ A) (bound : ∀ i j, |(M i j:ℝ)| ≤ A)
    (pay : A*n ≤ ∑ x, fee1204 A*falling482 11 (f x)) :
    0 ≤ pair1182 f (fun _ x y => score1204 M x y + fee1204 A*falling482 11 x) := by
  rw [translate1205]
  have z (i j : ℕ) : i*(j:ℝ)*(-A) ≤ score1204 M i j := by
    unfold score1204
    split
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr ha)
    · exact mul_le_mul_of_nonneg_left (abs_le.mp (bound _ _)).1 (by positivity)
  have w := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => z (f x) (f y)
  simp only [← sum_mul,← mul_sum,← Nat.cast_sum,total] at w
  linarith [mul_le_mul_of_nonneg_right pay (Nat.cast_nonneg (α:=ℝ) n)]

end Gap

open Finset
namespace Gap

def norm1207 (m : Fin 4) : ℤ :=
  [3350608830,6226628,84558022000,59632013000].getD m.val 0

lemma bounds1207 (m : Fin 4) :
    0 ≤ (norm1207 m : ℝ) ∧ ∀ i j, |(matrix1200 m i j:ℝ)| ≤ norm1207 m := by
  have a : ∀ a : Fin 4, 0 ≤ norm1207 a ∧ ∀ i j, |matrix1200 a i j| ≤ norm1207 a := by
    decide +kernel
  exact ⟨by exact_mod_cast (a m).1,fun i j => by exact_mod_cast (a m).2 i j⟩

theorem lower1207 (n : ℕ) [NeZero n] (m : Fin 4) :
    lower1187 n (score1204 (matrix1200 m)) (fee1204 (norm1207 m)) := by
  intro f total no
  obtain ⟨ha,bound⟩ := bounds1207 m
  by_cases b : ∀ t, (∑ x, charge1201 t (f x)) < 0
  · have h : ¬ ∀ k > 10, (∑ x, stage953 k (f x)) < n := fun h =>
      no (budget1202 f total b h)
    push Not at h
    obtain ⟨k,hk,miss⟩ := h
    exact coarse1206 f total _ _ ha bound (bad1206 f k hk miss _ ha)
  push Not at b
  obtain ⟨t,fail⟩ := b
  exact paid1205 f total _ _ ha bound (test1203 f _ (valid1200 m) t fail)

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def bias1208 (p : I → ℝ) (a : I → ℝ) (e z N : ℝ) (q : I → ℝ) :=
  (∑ i, (q i - p i)*a i) + z*(∑ i,p i^2) - e*(∑ i,p i*q i)^2 - N

noncomputable def offset1208 (p a : I → ℝ) (z N : ℝ) :=
  z*(∑ i,p i^2) - N - (∑ i,a i*p i)

omit [DecidableEq I] in
lemma mean1208 (p a : I → ℝ) (e z N : ℝ) (c : I → I → ℝ)
    (h : e*(∑ i, ∑ j,p i*p j*c i j) + N ≤ z*(∑ i,p i^2)) :
    0 ≤ offset1208 p a z N + (∑ i,a i*p i) + (∑ i,∑ j,-e*p i*p j*c i j) := by
  simp only [offset1208,mul_assoc,← mul_sum] at h ⊢
  rw [neg_mul]
  linarith

lemma biasEq1208 (p a : I → ℝ) (e z N : ℝ) (q : I → ℝ) (bits : ∀ i, q i=0 ∨ q i=1) :
    adjust1185 a (fun i j => -e*p i*p j) (offset1208 p a z N) q =
    bias1208 p a e z N q := by
  have prod (i j) : prod1185 q i j=q i*q j := by
    unfold prod1185
    split
    · subst j
      rcases bits i with z|z <;> simp [z]
    · rfl
  have eq : (∑ i, ∑ j, -e*p i*p j*prod1185 q i j) = -e*(∑ i,p i*q i)^2 := by
    rw [sq,sum_mul_sum]
    simp only [mul_sum,prod]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  unfold adjust1185 offset1208 bias1208
  rw [eq]
  simp only [sub_mul,sum_sub_distrib,mul_comm (q _) (a _),mul_comm (p _) (a _)]
  ring

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

def wins1209 (p : I → ℝ) (m : Fin 4) (a : I → ℝ) (e z N : ℝ) :=
  ∀ l : List I, l.Nodup → l.toFinset = univ →
  ∀ q : I → ℝ, (∀ i, q i=0 ∨ q i=1) →
    eval1181 p q l (score1204 (matrix1200 m)) + fee1204 (norm1207 m) +
    bias1208 p a e z N q < 0

lemma apply1209 {n : ℕ} [NeZero n] (V : I → Finset (Fin n)) (pos : ∀ i, 0 < (V i).card)
    (total : ∑ i, (V i).card = n) (m : Fin 4) (a : I → ℝ) (e z N : ℝ)
    (mean : e*(∑ i, ∑ j,share954 V i*share954 V j*corr954 V i j) + N ≤ z*(∑ i,share954 V i^2))
    (win : wins1209 (share954 V) m a e z N) :
    ∃ v : I → Fin n, budget953 (fun x => ∑ i, if x+v i ∈ V i then 1 else 0) := by
  let l := (univ : Finset I).toList
  have nd : l.Nodup := nodup_toList _
  have full : l.toFinset=univ := toList_toFinset _
  have h := (bounds1207 m).1
  refine shifts1188 V pos total l nd full _ a _ _ _
    (show 0 ≤ fee1204 (norm1207 m) by unfold fee1204;positivity)
    (mean1208 _ _ e z N _ mean) (lower1207 n m) ?_
  intro q bits
  rw [biasEq1208 _ _ _ _ _ _ bits]
  exact win l nd full q bits

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def dilute1210 (p : I → ℝ) (F G : ℝ) := fun i => F*p i + G*p i^2

noncomputable def focus1210 (p : I → ℝ) (j : I) (F G E D H J : ℝ) := fun i =>
  if i=j then E+J*p j else dilute1210 p (F+D*p j) (G+H*p j) i

def mild1210 := ∀ (I : Type) [Fintype I] [DecidableEq I] (p : I → ℝ),
  (∀ i, 0 < p i) → (∑ i,p i)=1 → (∀ i, p i ≤ 1/5) →
  wins1209 p 0 (dilute1210 p (-201643020) (-567661670)) 394403936 310001494 0 ∧
  wins1209 p 1 (dilute1210 p (-437457) (-1007968)) 0 427258 31189

def middle1210 := ∀ (I : Type) [Fintype I] [DecidableEq I] (p : I → ℝ),
  (∀ i, 0 < p i) → (∑ i,p i)=1 → ∀ j, 1/5 ≤ p j → p j ≤ 3/10 →
  (∀ i, i ≠ j → p i ≤ 3/10) →
  wins1209 p 2 (focus1210 p j (-11434469000) 26474613000 2704583000
    6147903000 (-84540022000) (-18334487000)) 0 0 0

def strong1210 := ∀ (I : Type) [Fintype I] [DecidableEq I] (p : I → ℝ),
  (∀ i, 0 < p i) → (∑ i,p i)=1 → ∀ j, 3/10 ≤ p j → p j ≤ 103/200 →
  (∀ i, i ≠ j → p i ≤ 1/2) →
  wins1209 p 3 (focus1210 p j (-4808662000) 2888234000 (-1290405000)
    (-5084834000) 26381162000 1390405000) 0 0 0

lemma other1210 (p : I → ℝ) (pos : ∀ i, 0 < p i) (full : (∑ i,p i)=1)
    (j : I) (mx : ∀ i, p i ≤ p j) (i : I) (ne : i ≠ j) : p i ≤ 1/2 := by
  have a : ∑ k ∈ ({i,j} : Finset I), p k ≤ ∑ k, p k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => (pos k).le
  rw [sum_pair ne,full] at a
  linarith [mx i]

end Gap

open Finset
namespace Gap

theorem close1211 (a : mild1210) (b : middle1210) (c : strong1210)
    (n : ℕ) [NeZero n] : remaining1178 n := by
  intro I _ _ V pos total low cap
  let p := share954 V
  have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have pp (i : I) : 0 < p i := div_pos (by exact_mod_cast pos i) nn
  have full : ∑ i,p i=1 := by
    unfold p share954
    simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,total]
    exact mul_inv_cancel₀ nn.ne'
  by_cases small : ∀ i, p i ≤ 1/5
  · obtain ⟨l,r⟩ := a I p pp full small
    rcases low with h|h
    · exact apply1209 V pos total 1 _ 0 427258 31189 (by simpa using h) r
    · exact apply1209 V pos total 0 _ 394403936 310001494 0 (by simpa using h) l
  push Not at small
  obtain ⟨k,hk⟩ := small
  obtain ⟨j,_,hm⟩ := exists_max_image univ p ⟨k,mem_univ _⟩
  have mx (i) := hm i (mem_univ i)
  rcases le_total (p j) (3/10) with h|h
  · exact apply1209 V pos total 2 _ 0 0 0 (by simp)
      (b I p pp full j (hk.le.trans (mx k)) h (fun i _ => (mx i).trans h))
  · exact apply1209 V pos total 3 _ 0 0 0 (by simp)
      (c I p pp full j h (cap j).le (other1210 p pp full j mx))

end Gap

open Finset
namespace Gap

variable {I : Type}

lemma commute1215 (p q r s : ℝ) (F : Score1181) :
    act1181 p q (act1181 r s F) = act1181 r s (act1181 p q F) := by
  funext a b
  unfold act1181
  ring

lemma perm1215 (p q : I → ℝ) {l r : List I} (e : l.Perm r) (F : Score1181) :
    eval1181 p q l F = eval1181 p q r F := by
  induction e generalizing F with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap a b l =>
    simp only [eval1181]
    rw [commute1215]
  | trans _ _ left right => exact (left F).trans (right F)

lemma append1215 (p q : I → ℝ) (l r : List I) (F : Score1181) :
    ∃ G : Score1181, ∀ u : I → ℝ, (∀ i ∈ l, u i=p i) →
      eval1181 u q (l++r) F = eval1181 u q r G := by
  induction l generalizing F with
  | nil => exact ⟨F,fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨G,h⟩ := ih (act1181 (p i) (q i) F)
    refine ⟨G,fun u m => ?_⟩
    rw [List.cons_append,eval1181,m i (by simp)]
    exact h u (fun j e => m j (by simp [e]))

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

def move1217 (p : I → ℝ) (i j : I) (x y : ℝ) :=
  Function.update (Function.update p i x) j y

lemma sum1217 (p : I → ℝ) (i j : I) (ne : i ≠ j) (x y : ℝ) (f : I → ℝ → ℝ) :
    (∑ k, f k (move1217 p i j x y k)) =
    (∑ k ∈ univ \ {i,j}, f k (p k)) + (f i x + f j y) := by
  rw [← sum_sdiff (subset_univ ({i,j} : Finset I)),sum_pair ne]
  congr 1
  · refine sum_congr rfl fun k m => ?_
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at m
    simp [move1217,m.2.1,m.2.2]
  · simp [move1217,ne]

lemma end1217 (l : List I) (nd : l.Nodup) (full : l.toFinset = univ)
    (i j : I) (ne : i ≠ j) : l.Perm ((univ \ {i,j}).toList ++ [i,j]) := by
  apply (List.perm_ext_iff_of_nodup nd _).mpr
  · intro a
    rw [← List.mem_toFinset,full]
    simp
    tauto
  · rw [List.nodup_append]
    refine ⟨nodup_toList _,by simp [ne],?_⟩
    simp

lemma eval1217 (p q : I → ℝ) (l : List I) (nd : l.Nodup) (full : l.toFinset = univ)
    (F : Score1181) (i j : I) (ne : i ≠ j) (h : q i=q j) (s : ℝ) :
    ∃ c d : ℝ, ∀ x y : ℝ, x+y=s →
      eval1181 (move1217 p i j x y) q l F = c+d*(x*y) := by
  obtain ⟨G,g⟩ := append1215 p q (univ \ {i,j}).toList [i,j] F
  let u := act1181 1 (q j) G 0 0
  refine ⟨G 0 0+s*(u-G 0 0),act1181 1 (q j) (act1181 1 (q j) G) 0 0-2*u+G 0 0,?_⟩
  intro x y e
  rw [perm1215 _ _ (end1217 l nd full i j ne),g]
  · simp only [eval1181,move1217,Function.update_of_ne ne,Function.update_self,h,← e]
    unfold u act1181
    ring
  · intro k m
    simp only [mem_toList,mem_sdiff,mem_insert,mem_singleton,not_or] at m
    simp [move1217,m.2.1,m.2.2]

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def obj1218 (q : I → ℝ) (l : List I) (M : Score1181) (h : ℝ)
    (a : I → ℝ → ℝ) (e z N : ℝ) (p : I → ℝ) :=
  eval1181 p q l M + h + bias1208 p (fun k => a k (p k)) e z N q

lemma curve1218 (p q : I → ℝ) (l : List I) (nd : l.Nodup) (full : l.toFinset = univ)
    (M : Score1181) (h : ℝ) (a : I → ℝ → ℝ) (e z N F G : ℝ)
    (i j : I) (ne : i ≠ j) (same : q i=q j)
    (fi : ∀ t, a i t = F*t+G*t^2) (fj : ∀ t, a j t = F*t+G*t^2) (s : ℝ) :
    ∃ c d : ℝ, ∀ x y : ℝ, x+y=s →
      obj1218 q l M h a e z N (move1217 p i j x y) = c+d*(x*y) := by
  obtain ⟨b,r,law⟩ := eval1217 p q l nd full M i j ne same s
  let T := univ \ {i,j}
  let A := ∑ k ∈ T, (q k - p k)*a k (p k)
  let B := ∑ k ∈ T, p k^2
  let C := ∑ k ∈ T, p k*q k
  refine ⟨b+h+(A+(q j-s)*(F*s+G*s^2)+z*(B+s^2)-e*(C+s*q j)^2-N),
    r+2*F-2*q j*G+3*s*G-2*z,?_⟩
  intro x y g
  unfold obj1218 bias1208
  rw [law x y g,sum1217 p i j ne x y (fun k t => (q k-t)*a k t),
    sum1217 p i j ne x y (fun _ t => t^2),sum1217 p i j ne x y (fun k t => t*q k),
    fi,fj,same,← g]
  unfold A B C T
  ring

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
lemma cont1219 (q : I → ℝ) (l : List I) (M : (I → ℝ) → Score1181)
    (hc : ∀ a b, Continuous fun p => M p a b) :
    Continuous fun p => eval1181 p q l (M p) := by
  induction l generalizing M with
  | nil => exact hc 0 0
  | cons i l ih =>
    simp only [eval1181]
    apply ih
    intro a b
    unfold act1181
    fun_prop

omit [DecidableEq I] in
lemma objCont1219 (q : I → ℝ) (l : List I) (M : Score1181) (h : ℝ)
    (a : I → ℝ → ℝ) (e z N : ℝ) (hc : ∀ i, Continuous (a i)) :
    Continuous (obj1218 q l M h a e z N) := by
  have t := cont1219 q l (fun _ => M) (fun _ _ => continuous_const)
  unfold obj1218 bias1208
  fun_prop

omit [DecidableEq I] in
lemma max1219 (lo hi p : I → ℝ) (hp : p ∈ Set.Icc lo hi) (s : ∑ i,p i=1)
    (f : (I → ℝ) → ℝ) (c : Continuous f) :
    ∃ r ∈ Set.Icc lo hi, (∑ i,r i)=1 ∧ f p ≤ f r ∧
      ∀ u ∈ Set.Icc lo hi, (∑ i,u i)=1 →
        f u ≤ f r ∧ (f r ≤ f u → (∑ i,u i^2) ≤ ∑ i,r i^2) := by
  let S := Set.Icc lo hi ∩ {u : I → ℝ | ∑ i,u i=1}
  have cs : IsCompact S := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have ps : p ∈ S := ⟨hp,s⟩
  obtain ⟨w,hw,win⟩ := cs.exists_isMaxOn ⟨p,ps⟩ c.continuousOn
  have cs' := cs.inter_right (isClosed_le (continuous_const (y := f w)) c)
  obtain ⟨r,⟨hr,hr'⟩,best⟩ := cs'.exists_isMaxOn ⟨w,hw,le_refl (f w)⟩
    (f := fun u => ∑ i,u i^2) (by fun_prop)
  refine ⟨r,hr.1,hr.2,(win ps).trans hr',fun u hu su => ?_⟩
  have us : u ∈ S := ⟨hu,su⟩
  exact ⟨(win us).trans hr',fun h => best ⟨us,le_trans hr' h⟩⟩

end Gap

open Finset
namespace Gap

lemma less1220 (P x y : ℝ) (hx : 0 < x) (h : x ≤ y) (hy : y < P) :
    ∃ u v : ℝ, u ∈ Set.Icc 0 P ∧ v ∈ Set.Icc 0 P ∧ u+v=x+y ∧ u*v < x*y := by
  obtain ⟨t,a,b⟩ := exists_between (lt_min hx (sub_pos.mpr hy))
  obtain ⟨b,c⟩ := lt_min_iff.mp b
  refine ⟨x-t,y+t,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by ring,?_⟩
  nlinarith [mul_pos a (show 0 < y-x+t by linarith)]

lemma equal1220 (P x y c d : ℝ) (hx : 0 < x) (hx' : x < P) (hy : 0 < y) (hy' : y < P)
    (best : ∀ u v : ℝ, u ∈ Set.Icc 0 P → v ∈ Set.Icc 0 P → u+v=x+y →
      c+d*(u*v) ≤ c+d*(x*y) ∧ (c+d*(x*y) ≤ c+d*(u*v) → u^2+v^2 ≤ x^2+y^2)) :
    x=y := by
  by_contra ne
  have mid : (x+y)/2 ∈ Set.Icc 0 P := ⟨by linarith,by linarith⟩
  have r := (best _ _ mid mid (by ring)).1
  have d0 : d ≤ 0 := by
    by_contra! dh
    have g : x*y < (x+y)/2*((x+y)/2) := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    linarith [mul_lt_mul_of_pos_left g dh]
  have spread : ∃ u v : ℝ, u ∈ Set.Icc 0 P ∧ v ∈ Set.Icc 0 P ∧ u+v=x+y ∧ u*v < x*y := by
    rcases le_total x y with h|h
    · exact less1220 P x y hx h hy'
    obtain ⟨v,u,a,b,k,m⟩ := less1220 P y x hy h hx'
    exact ⟨u,v,b,a,by linarith,by linarith⟩
  obtain ⟨u,v,a,b,k,m⟩ := spread
  have h := (best u v a b k).2 (add_le_add_right (mul_le_mul_of_nonpos_left m.le d0) _)
  nlinarith [congrArg (fun t => t^2) k]

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

def fixed1221 (s : Finset I) (p : I → ℝ) (P : ℝ) : I → ℝ :=
  fun i => if i ∈ s then P else p i

def box1221 (s : Finset I) (p : I → ℝ) (P : ℝ) :=
  Set.Icc (fixed1221 s p 0) (fixed1221 s p P)

omit [Fintype I] in
lemma mem1221 (s : Finset I) (p : I → ℝ) (P : ℝ) (r : I → ℝ) :
    r ∈ box1221 s p P ↔ (∀ i ∈ s, r i ∈ Set.Icc 0 P) ∧ (∀ i ∉ s, r i=p i) := by
  constructor
  · intro ⟨l,h⟩
    exact ⟨fun i m => ⟨by simpa [fixed1221,m] using l i,by simpa [fixed1221,m] using h i⟩,
      fun i m => le_antisymm (by simpa [fixed1221,m] using h i) (by simpa [fixed1221,m] using l i)⟩
  · intro ⟨l,h⟩
    constructor <;> intro i <;> by_cases m : i ∈ s
    · simpa [fixed1221,m] using (l i m).1
    · simp [fixed1221,m,h i m]
    · simpa [fixed1221,m] using (l i m).2
    · simp [fixed1221,m,h i m]

omit [Fintype I] in
lemma stay1221 {s : Finset I} {p : I → ℝ} {P : ℝ} {r : I → ℝ}
    (mem : r ∈ box1221 s p P) {i j : I} (mi : i ∈ s) (mj : j ∈ s)
    {u v : ℝ} (hu : u ∈ Set.Icc 0 P) (hv : v ∈ Set.Icc 0 P) :
    move1217 r i j u v ∈ box1221 s p P := by
  rw [mem1221] at mem ⊢
  constructor <;> intro k m <;> by_cases b : k=j
  · subst k
    simpa [move1217] using hv
  · by_cases a : k=i
    · subst k
      simpa [move1217,b] using hu
    simpa [move1217,a,b] using mem.1 k m
  · subst k
    contradiction
  · have a : k ≠ i := by rintro rfl;contradiction
    simpa [move1217,a,b] using mem.2 k m

lemma vary1221 (r : I → ℝ) (i j : I) (ne : i ≠ j) (u v : ℝ) (g : ℝ → ℝ) :
    (∑ k, g (move1217 r i j u v k)) =
    (∑ k,g (r k)) - (g (r i)+g (r j)) + (g u+g v) := by
  rw [sum1217 r i j ne u v (fun _ x => g x),← sum_sdiff (subset_univ ({i,j} : Finset I)),sum_pair ne]
  ring

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

def flat1222 (s : Finset I) (P : ℝ) (r q : I → ℝ) :=
  ∀ i ∈ s, ∀ j ∈ s, q i=q j → 0 < r i → r i < P → 0 < r j → r j < P → r i=r j

theorem equalize1222 (p q : I → ℝ) (l : List I) (nd : l.Nodup) (full : l.toFinset = univ)
    (M : Score1181) (h : ℝ) (a : I → ℝ → ℝ) (e z N F G : ℝ) (hc : ∀ i, Continuous (a i))
    (s : Finset I) (P : ℝ) (unit : (∑ i,p i)=1) (hp : ∀ i ∈ s,p i ∈ Set.Icc 0 P)
    (eq : ∀ i ∈ s, ∀ t, a i t = F*t+G*t^2) :
    ∃ r ∈ box1221 s p P, (∑ i,r i)=1 ∧ flat1222 s P r q ∧
      obj1218 q l M h a e z N p ≤ obj1218 q l M h a e z N r := by
  have pm : p ∈ box1221 s p P := (mem1221 _ _ _ _).mpr ⟨hp,fun _ _ => rfl⟩
  let f := obj1218 q l M h a e z N
  obtain ⟨r,m,t,w,best⟩ := max1219 _ _ p pm unit f (objCont1219 _ _ _ _ _ _ _ _ hc)
  refine ⟨r,m,t,?_,w⟩
  intro i mi j mj same xi xi' yj yj'
  by_cases ne : i=j
  · rw [ne]
  obtain ⟨c,d,g⟩ := curve1218 r q l nd full M h a e z N F G i j ne same (eq i mi) (eq j mj) (r i+r j)
  have rg : f r=c+d*(r i*r j) := by
    simpa [f,move1217] using g (r i) (r j) rfl
  apply equal1220 P (r i) (r j) c d xi xi' yj yj'
  intro u v hu hv sum
  have eq : ∑ k, move1217 r i j u v k=1 := by
    rw [vary1221 r i j ne u v (fun x => x),t,sum]
    ring
  have b := best _ (stay1221 m mi mj hu hv) eq
  have fg : f (move1217 r i j u v) = c+d*(u*v) := g u v sum
  rw [rg,fg,vary1221 r i j ne u v (fun x => x^2)] at b
  exact ⟨b.1,fun k => by linarith [b.2 k]⟩

end Gap

open Finset
namespace Gap

variable {I : Type}

def bins1224 (p q : I → ℝ) (l : List I) (P x y : ℝ) (c d u v : ℕ) :=
  (∀ M, eval1181 p q l M =
    (act1181 y 0)^[v] ((act1181 x 1)^[u] ((act1181 P 0)^[d] ((act1181 P 1)^[c] M))) 0 0) ∧
  ∀ f : ℝ → ℝ → ℝ, (∀ a, f 0 a=0) →
    (l.map (fun k => f (p k) (q k))).sum =
    c*f P 1 + d*f P 0 + u*f x 1 + v*f y 0

lemma pass1224 (x y b t : ℝ) (n : ℕ) (M : Score1181) :
    (act1181 x b)^[n] (act1181 y t M) = act1181 y t ((act1181 x b)^[n] M) :=
  Function.Commute.iterate_left (f := act1181 x b) (g := act1181 y t) (commute1215 x b y t) n M

lemma binsExist1224 (p q : I → ℝ) (P x y : ℝ) (l : List I)
    (h : ∀ i ∈ l, p i=0 ∨ (p i=P ∧ q i=1) ∨ (p i=P ∧ q i=0) ∨
      (p i=x ∧ q i=1) ∨ (p i=y ∧ q i=0)) :
    ∃ c d u v : ℕ, bins1224 p q l P x y c d u v := by
  induction l with
  | nil => exact ⟨0,0,0,0,fun _ => rfl,fun _ _ => by simp⟩
  | cons i l ih =>
    obtain ⟨c,d,u,v,a,b⟩ := ih (fun j m => h j (by simp [m]))
    rcases h i (by simp) with e|⟨e,g⟩|⟨e,g⟩|⟨e,g⟩|⟨e,g⟩
    · refine ⟨c,d,u,v,?_,?_⟩
      · intro M
        have he : act1181 0 (q i) M=M := by funext a b; simp [act1181]
        rw [eval1181,e,he,a]
      · intro f hz
        simp [e,hz,b f hz]
    · refine ⟨c+1,d,u,v,?_,?_⟩
      · intro M
        rw [eval1181,e,g,a,Function.iterate_succ_apply]
      · intro f hz
        rw [List.map_cons,List.sum_cons,e,g,b f hz,Nat.cast_add,Nat.cast_one]
        ring
    · refine ⟨c,d+1,u,v,?_,?_⟩
      · intro M
        rw [eval1181,e,g,a,pass1224,Function.iterate_succ_apply]
      · intro f hz
        rw [List.map_cons,List.sum_cons,e,g,b f hz,Nat.cast_add,Nat.cast_one]
        ring
    · refine ⟨c,d,u+1,v,?_,?_⟩
      · intro M
        rw [eval1181,e,g,a,pass1224,pass1224,Function.iterate_succ_apply]
      · intro f hz
        rw [List.map_cons,List.sum_cons,e,g,b f hz,Nat.cast_add,Nat.cast_one]
        ring
    · refine ⟨c,d,u,v+1,?_,?_⟩
      · intro M
        rw [eval1181,e,g,a,pass1224,pass1224,pass1224,Function.iterate_succ_apply]
      · intro f hz
        rw [List.map_cons,List.sum_cons,e,g,b f hz,Nat.cast_add,Nat.cast_one]
        ring

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
lemma representative1225 {s : Finset I} {P : ℝ} {r q : I → ℝ} (a : ℝ) (hp : 0 ≤ P)
    (flat : flat1222 s P r q) : ∃ t ∈ Set.Icc 0 P,
      ∀ i ∈ s, q i=a → 0 < r i → r i < P → r i=t := by
  by_cases h : ∃ j ∈ s, q j=a ∧ 0 < r j ∧ r j < P
  · obtain ⟨j,m,e,u,v⟩ := h
    exact ⟨r j,⟨u.le,v.le⟩,fun i l g x y => flat i l j m (g.trans e.symm) x y u v⟩
  exact ⟨0,⟨le_rfl,hp⟩,fun i m e l u => False.elim (h ⟨i,m,e,l,u⟩)⟩

omit [Fintype I] in
lemma types1225 (s : Finset I) (P : ℝ) (hp : 0 ≤ P) (r q : I → ℝ) (l : List I)
    (full : l.toFinset=s) (hr : ∀ i ∈ s, r i ∈ Set.Icc 0 P)
    (flat : flat1222 s P r q) (bits : ∀ i, q i=0 ∨ q i=1) :
    ∃ x ∈ Set.Icc 0 P, ∃ y ∈ Set.Icc 0 P, ∃ c d u v, bins1224 r q l P x y c d u v := by
  obtain ⟨x,hx,a⟩ := representative1225 1 hp flat
  obtain ⟨y,hy,b⟩ := representative1225 0 hp flat
  refine ⟨x,hx,y,hy,binsExist1224 _ _ _ _ _ _ ?_⟩
  intro i m
  have mi : i ∈ s := by rwa [← full,List.mem_toFinset]
  obtain ⟨lo,hi⟩ := hr i mi
  rcases lo.eq_or_lt with h|h
  · exact .inl h.symm
  rcases hi.eq_or_lt with e|e
  · rcases bits i with z|z
    · exact .inr (.inr (.inl ⟨e,z⟩))
    · exact .inr (.inl ⟨e,z⟩)
  rcases bits i with z|z
  · exact .inr (.inr (.inr (.inr ⟨b i mi z h e,z⟩)))
  · exact .inr (.inr (.inr (.inl ⟨a i mi z h e,z⟩)))

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

def tax1226 (F G t a : ℝ) := (a-t)*(F*t+G*t^2)

def simple1226 (P R : ℝ) (M : Score1181) (h F G e z : ℝ) :=
  ∀ c d u v : ℕ, ∀ x ∈ Set.Icc 0 P, ∀ y ∈ Set.Icc 0 P,
    (c+d:ℝ)*P+u*x+v*y=R →
    (act1181 y 0)^[v] ((act1181 x 1)^[u] ((act1181 P 0)^[d] ((act1181 P 1)^[c] M))) 0 0
      + h + (c*tax1226 F G P 1+d*tax1226 F G P 0+u*tax1226 F G x 1+v*tax1226 F G y 0)
      + z*((c+d:ℝ)*P^2+u*x^2+v*y^2) - e*(c*P+u*x)^2 < 0

omit [Fintype I] in
lemma apply1226 {P R : ℝ} {M : Score1181} {h F G e z : ℝ}
    (law : simple1226 P R M h F G e z) (hp : 0 ≤ P) (s : Finset I)
    (r q : I → ℝ) (l : List I) (nd : l.Nodup) (full : l.toFinset=s)
    (hr : ∀ i ∈ s, r i ∈ Set.Icc 0 P) (flat : flat1222 s P r q)
    (bits : ∀ i, q i=0 ∨ q i=1) (sum : ∑ i ∈ s,r i=R) :
    eval1181 r q l M+h+(∑ i ∈ s,tax1226 F G (r i) (q i))+
    z*(∑ i ∈ s,r i^2)-e*(∑ i ∈ s,r i*q i)^2 < 0 := by
  obtain ⟨x,hx,y,hy,c,d,u,v,b,g⟩ := types1225 s P hp r q l full hr flat bits
  have t (f : ℝ → ℝ → ℝ) (w : ∀ a, f 0 a=0) :
      (∑ i ∈ s,f (r i) (q i)) = c*f P 1+d*f P 0+u*f x 1+v*f y 0 := by
    rw [← full,List.sum_toFinset _ nd,g f w]
  rw [t (fun x _ => x) (by simp)] at sum
  rw [b,t (tax1226 F G) (by simp [tax1226]),t (fun x _ => x^2) (by simp),
    t (fun x b => x*b) (by simp)]
  simpa only [add_mul,mul_zero,mul_one,add_zero] using law c d u v x hx y hy (by linarith)

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def mat1227 (m : Fin 4) := score1204 (matrix1200 m)
noncomputable def err1227 (m : Fin 4) := fee1204 (norm1207 m)

lemma diffuse1227 (P : ℝ) (hp : 0 ≤ P) (m : Fin 4) (F G e z N : ℝ)
    (test : simple1226 P 1 (mat1227 m) (err1227 m-N) F G e z) (p : I → ℝ)
    (pos : ∀ i, 0 < p i) (unit : (∑ i,p i)=1) (cap : ∀ i,p i ≤ P) :
    wins1209 p m (dilute1210 p F G) e z N := by
  intro l nd full q bits
  let a := fun (_ : I) (t : ℝ) => F*t+G*t^2
  obtain ⟨r,mem,sum,flat,inc⟩ := equalize1222 p q l nd full (mat1227 m) (err1227 m) a
    e z N F G (by unfold a;intro;fun_prop) univ P unit (fun i _ => ⟨(pos i).le,cap i⟩)
    (fun _ _ _ => rfl)
  apply lt_of_le_of_lt inc
  have b := apply1226 test hp univ r q l nd full ((mem1221 _ _ _ _).mp mem).1 flat bits sum
  unfold obj1218 bias1208
  unfold tax1226 at b
  unfold a
  linarith

def light1227 :=
  simple1226 (1/5) 1 (mat1227 0) (err1227 0-0) (-201643020) (-567661670) 394403936 310001494 ∧
  simple1226 (1/5) 1 (mat1227 1) (err1227 1-31189) (-437457) (-1007968) 0 427258

lemma light1227_ok (h : light1227) : mild1210 := by
  intro I _ _ p pos unit cap
  exact ⟨diffuse1227 _ (by norm_num) 0 _ _ _ _ 0 h.1 p pos unit cap,
    diffuse1227 _ (by norm_num) 1 _ _ _ _ 31189 h.2 p pos unit cap⟩

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

def head1228 (P b a : ℝ) (m : Fin 4) (F G E : ℝ) :=
  simple1226 P (1-b) (act1181 b a (mat1227 m)) (err1227 m+(a-b)*E) F G 0 0

noncomputable def scale1228 (j : I) (F G E : ℝ) (i : I) (t : ℝ) :=
  if i=j then E else F*t+G*t^2

lemma first1228 (P b : ℝ) (hp : 0 ≤ P) (m : Fin 4) (F G E : ℝ)
    (r q : I → ℝ) (j : I) (bits : ∀ i,q i=0 ∨ q i=1)
    (l : List I) (nd : l.Nodup) (full : l.toFinset=univ)
    (hr : ∀ i ∈ univ.erase j,r i ∈ Set.Icc 0 P)
    (flat : flat1222 (univ.erase j) P r q) (sum : ∑ i,r i=1) (hj : r j=b)
    (test : head1228 P b (q j) m F G E) :
    obj1218 q l (mat1227 m) (err1227 m) (scale1228 j F G E) 0 0 0 r < 0 := by
  let L := (univ.erase j).toList
  have n : L.Nodup := nodup_toList _
  have f : L.toFinset = univ.erase j := toList_toFinset _
  have per : l.Perm (j::L) := by
    refine (List.perm_ext_iff_of_nodup nd (List.nodup_cons.mpr ⟨?_,n⟩)).mpr ?_
    · simp [L]
    · intro k
      rw [← List.mem_toFinset,full,← List.mem_toFinset (l:=j::L),List.toFinset_cons,f,
        insert_erase (mem_univ _)]
  have t := sum_erase_add univ r (mem_univ j)
  rw [sum,hj] at t
  have u := apply1226 test hp _ r q L n f hr flat bits (by linarith)
  have pay : (∑ i,(q i-r i)*scale1228 j F G E i (r i)) =
      (∑ i ∈ univ.erase j,tax1226 F G (r i) (q i))+(q j-b)*E := by
    rw [← sum_erase_add _ _ (mem_univ j)]
    congr 1
    · exact sum_congr rfl fun i h => by simp [scale1228,(mem_erase.mp h).1,tax1226]
    · simp [scale1228,hj]
  unfold obj1218 bias1208
  rw [perm1215 _ _ per,eval1181,hj,pay]
  linarith

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

def peak1229 (P lo hi : ℝ) (m : Fin 4) (F G E D H J : ℝ) :=
  ∀ b ∈ Set.Icc lo hi, ∀ a : ℝ, a=0 ∨ a=1 →
    head1228 P b a m (F+D*b) (G+H*b) (E+J*b)

lemma peak1229_ok {P lo hi : ℝ} (hp : 0 ≤ P) {m : Fin 4} {F G E D H J : ℝ}
    (test : peak1229 P lo hi m F G E D H J) (p : I → ℝ)
    (pos : ∀ i, 0 < p i) (unit : (∑ i,p i)=1) (j : I) (low : lo ≤ p j)
    (high : p j ≤ hi) (cap : ∀ i,i ≠ j → p i ≤ P) :
    wins1209 p m (focus1210 p j F G E D H J) 0 0 0 := by
  intro l nd full q bits
  let a := scale1228 j (F+D*p j) (G+H*p j) (E+J*p j)
  have hc (i : I) : Continuous (a i) := by
    unfold a scale1228
    by_cases h : i=j <;> simp only [h,↓reduceIte] <;> fun_prop
  obtain ⟨r,mem,sum,flat,inc⟩ := equalize1222 p q l nd full (mat1227 m) (err1227 m) a
    0 0 0 (F+D*p j) (G+H*p j) hc (univ.erase j) P unit
    (fun i h => ⟨(pos i).le,cap i (mem_erase.mp h).1⟩)
    (fun i h t => by simp [a,scale1228,(mem_erase.mp h).1])
  obtain ⟨hr,hj⟩ := (mem1221 _ _ _ _).mp mem
  exact inc.trans_lt (first1228 P (p j) hp m _ _ _ r q j bits l nd full hr flat sum
    (hj j (notMem_erase _ _)) (test (p j) ⟨low,high⟩ (q j) (bits j)))

def bands1229 :=
  peak1229 (3/10) (1/5) (3/10) 2 (-11434469000) 26474613000 2704583000
    6147903000 (-84540022000) (-18334487000) ∧
  peak1229 (1/2) (3/10) (103/200) 3 (-4808662000) 2888234000 (-1290405000)
    (-5084834000) 26381162000 1390405000

lemma bands1229_ok (h : bands1229) : middle1210 ∧ strong1210 := by
  constructor
  · intro I _ _
    exact peak1229_ok (by norm_num) h.1
  · intro I _ _
    exact peak1229_ok (by norm_num) h.2

end Gap

open Finset
namespace Gap

noncomputable def delta1232 (a : ℝ) (M : Score1181) : Score1181 := fun i j =>
  M (i+1) j + M i (j+1) - 2*M i j +
    a*(M (i+1) (j+1)-M (i+1) j-M i (j+1)+M i j)

lemma expand1232 (a x : ℝ) (M : Score1181) (i j : ℕ) :
    act1181 x a M i j = M i j+x*delta1232 a M i j := by
  unfold act1181 delta1232
  ring

lemma linear1232 (x a t : ℝ) (M N : Score1181) (k : ℕ) :
    (act1181 x a)^[k] (fun i j => M i j+t*N i j) =
    fun i j => (act1181 x a)^[k] M i j+t*(act1181 x a)^[k] N i j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i j
    simp only [Function.iterate_succ_apply',ih,act1181]
    ring

noncomputable def real1232 (x y : ℝ) (u v : ℕ) (M : Score1181) :=
  (act1181 x 1)^[u] ((act1181 y 0)^[v] M) 0 0

lemma next1232 (x y : ℝ) (u v : ℕ) (M : Score1181) :
    real1232 x y u (v+1) M = real1232 x y u v M + y*real1232 x y u v (delta1232 0 M) := by
  have e : act1181 y 0 M = fun i j => M i j+y*delta1232 0 M i j :=
    funext fun i => funext fun j => expand1232 _ _ _ i j
  unfold real1232
  rw [Function.iterate_succ_apply,e,linear1232,linear1232]

lemma base1232 (x y : ℝ) (u : ℕ) (M : Score1181) :
    real1232 x y (u+1) 0 M = real1232 x y u 0 M + x*real1232 x y u 0 (delta1232 1 M) := by
  have e : act1181 x 1 M = fun i j => M i j+x*delta1232 1 M i j :=
    funext fun i => funext fun j => expand1232 _ _ _ i j
  unfold real1232
  simp only [Function.iterate_zero_apply]
  rw [Function.iterate_succ_apply,e,linear1232]

end Gap

open Finset
namespace Gap

noncomputable def poly1233 (k u : ℕ) (x : ℝ) (f : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range k, (u.choose i : ℝ)*x^i*f (k-i) i

lemma pascal1233 (k u : ℕ) (x : ℝ) (f : ℕ → ℕ → ℝ) :
    poly1233 (k+1) (u+1) x f =
    poly1233 (k+1) u x f+x*poly1233 k u x (fun r i => f r (i+1)) := by
  unfold poly1233
  rw [sum_range_succ',sum_range_succ' (n:=k),mul_sum,add_right_comm,← sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => by
      rw [Nat.choose, Nat.cast_add,pow_succ,Nat.succ_sub_succ_eq_sub]
      ring
  · simp

lemma base1233 (k : ℕ) (x : ℝ) (f : ℕ → ℕ → ℝ) :
    poly1233 (k+1) 0 x f = f (k+1) 0 := by
  unfold poly1233
  rw [sum_range_succ']
  simp

noncomputable def slice1233 (k : ℕ) (x y : ℝ) (u v : ℕ) (M : Score1181) :=
  poly1233 k v y fun r j =>
    poly1233 r u x fun _ i => (delta1232 1)^[i] ((delta1232 0)^[j] M) 0 0

lemma next1233 (k : ℕ) (x y : ℝ) (u v : ℕ) (M : Score1181) :
    slice1233 (k+1) x y u (v+1) M =
    slice1233 (k+1) x y u v M + y*slice1233 k x y u v (delta1232 0 M) := by
  unfold slice1233
  rw [pascal1233]
  simp only [Function.iterate_succ_apply]

lemma first1233 (k : ℕ) (x y : ℝ) (u : ℕ) (M : Score1181) :
    slice1233 (k+1) x y (u+1) 0 M =
    slice1233 (k+1) x y u 0 M + x*slice1233 k x y u 0 (delta1232 1 M) := by
  unfold slice1233
  rw [base1233,base1233,pascal1233]
  cases k with
  | zero => simp [poly1233]
  | succ k => simp only [base1233,Function.iterate_zero_apply,Function.iterate_succ_apply]

end Gap

open Finset
namespace Gap

def norm1234 (M : Score1181) (A : ℝ) := ∀ i j, |M i j| ≤ A

lemma diff1234 {M : Score1181} {A : ℝ} (h : norm1234 M A) {a : ℝ} (b : a=0 ∨ a=1) :
    norm1234 (delta1232 a M) (4*A) := by
  intro i j
  have t := abs_le.mp (h i j)
  have l := abs_le.mp (h (i+1) j)
  have r := abs_le.mp (h i (j+1))
  have s := abs_le.mp (h (i+1) (j+1))
  unfold delta1232
  rcases b with rfl|rfl <;> apply abs_le.mpr <;> constructor <;> linarith

lemma step1234 {M : Score1181} {A : ℝ} (h : norm1234 M A) {a x : ℝ}
    (b : a=0 ∨ a=1) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    norm1234 (act1181 x a M) A := by
  intro i j
  have w (p q : ℕ) (u : ℝ) (hu : 0 ≤ u) := abs_le.mp
    (show |u*M p q| ≤ u*A by rw [abs_mul,abs_of_nonneg hu];exact mul_le_mul_of_nonneg_left (h p q) hu)
  obtain ⟨hl,hh⟩ := hx
  unfold act1181
  rcases b with rfl|rfl
  · have t := w i j (1-2*x) (by linarith)
    have l := w (i+1) j x hl
    have r := w i (j+1) x hl
    apply abs_le.mpr
    constructor <;> linarith
  · have t := w i j (1-x) (by linarith)
    have l := w (i+1) (j+1) x hl
    apply abs_le.mpr
    constructor <;> linarith

lemma iter1234 {M : Score1181} {A : ℝ} (h : norm1234 M A) {a x : ℝ}
    (b : a=0 ∨ a=1) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (n : ℕ) :
    norm1234 ((act1181 x a)^[n] M) A := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step1234 ih b hx

end Gap

open Finset
namespace Gap

noncomputable def rem1235 (k : ℕ) (r A : ℝ) :=
  A * (4*r)^k / (k.factorial:ℝ)

lemma step1235 (k : ℕ) (r x A : ℝ) (hr : 0 ≤ r) (hx : 0 ≤ x) (ha : 0 ≤ A) :
    rem1235 (k+1) r A + x*rem1235 k r (4*A) ≤ rem1235 (k+1) (r+x) A := by
  have t := (Commute.all (4*r) (4*x)).pow_add_mul_le_add_pow (by positivity) (by positivity) (k+1)
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,← mul_add] at t
  unfold rem1235
  have h : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  linarith [mul_le_mul_of_nonneg_left t ha]

lemma combine1235 {k : ℕ} {r x A a b c d : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (ha : 0 ≤ A)
    (l : |a-b| ≤ rem1235 (k+1) r A) (s : |c-d| ≤ rem1235 k r (4*A)) :
    |a+x*c-(b+x*d)| ≤ rem1235 (k+1) (r+x) A := by
  rw [show a+x*c-(b+x*d)=a-b+x*(c-d) by ring]
  refine (abs_add_le _ _).trans ((add_le_add l ?_).trans (step1235 k r x A hr hx ha))
  rw [abs_mul,abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left s hx

end Gap

open Finset
namespace Gap

lemma zero1236 (x y : ℝ) (u v : ℕ) {M : Score1181} {A : ℝ} (h : norm1234 M A)
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    |real1232 x y u v M-slice1233 0 x y u v M| ≤ rem1235 0 (u*x+v*y) A := by
  simp only [slice1233,poly1233,range_zero,sum_empty,sub_zero,rem1235,pow_zero,mul_one,
    Nat.factorial_zero,Nat.cast_one,div_one]
  exact iter1234 (iter1234 h (.inl rfl) hy v) (.inr rfl) hx u 0 0

lemma cut1236 (x y : ℝ) (u v k : ℕ) {M : Score1181} {A : ℝ} (ha : 0 ≤ A)
    (h : norm1234 M A) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    |real1232 x y u v M-slice1233 k x y u v M| ≤ rem1235 k (u*x+v*y) A := by
  have x0 := hx.1
  have y0 := hy.1
  induction v generalizing k M A with
  | zero =>
    induction u generalizing k M A with
    | zero =>
      cases k with
      | zero => exact zero1236 _ _ _ _ h hx hy
      | succ k => simp [slice1233,base1233,real1232,rem1235]
    | succ u ih =>
      cases k with
      | zero => exact zero1236 _ _ _ _ h hx hy
      | succ k =>
        rw [base1232,first1233,show ((u+1:ℕ):ℝ)*x+((0:ℕ):ℝ)*y = u*x+((0:ℕ):ℝ)*y+x by push_cast;ring]
        exact combine1235 (by positivity) x0 ha (ih _ ha h)
          (ih _ (by positivity) (diff1234 h (.inr rfl)))
  | succ v ih =>
    cases k with
    | zero => exact zero1236 _ _ _ _ h hx hy
    | succ k =>
      rw [next1232,next1233,show u*x+((v+1:ℕ):ℝ)*y = u*x+v*y+y by push_cast;ring]
      exact combine1235 (by positivity) y0 ha (ih _ ha h)
        (ih _ (by positivity) (diff1234 h (.inl rfl)))

end Gap

open Finset
namespace Gap

noncomputable def factor1238 (t x : ℝ) (i : ℕ) :=
  (∏ k ∈ range i,(t-k*x)) / (i.factorial:ℝ)

lemma factorEq1238 (u : ℕ) (x : ℝ) (i : ℕ) :
    factor1238 (u*x) x i = (u.choose i:ℝ)*x^i := by
  induction i with
  | zero => simp [factor1238]
  | succ i ih =>
    have e : (u.choose (i+1):ℝ)*((i:ℝ)+1) = (u.choose i:ℝ)*(u-i:ℝ) := by
      by_cases h : i ≤ u
      · have d := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq u i)
        simpa [Nat.cast_sub h] using d
      · simp [Nat.choose_eq_zero_of_lt (show u < i by omega),Nat.choose_eq_zero_of_lt (show u < i+1 by omega)]
    have r : factor1238 (u*x) x (i+1)=factor1238 (u*x) x i * ((u:ℝ)*x-i*x)/(i+1:ℝ) := by
      unfold factor1238
      rw [prod_range_succ,Nat.factorial_succ]
      push_cast
      field_simp
    rw [r,ih,div_eq_iff (by positivity),pow_succ]
    linear_combination -(x^i*x)*e

noncomputable def expr1238 (k : ℕ) (t w x y : ℝ) (M : Score1181) :=
  ∑ j ∈ range k, factor1238 w y j * ∑ i ∈ range (k-j),
    factor1238 t x i * (delta1232 1)^[i] ((delta1232 0)^[j] M) 0 0

lemma exprEq1238 (k : ℕ) (x y : ℝ) (u v : ℕ) (M : Score1181) :
    expr1238 k (u*x) (v*y) x y M = slice1233 k x y u v M := by
  simp only [expr1238,factorEq1238,slice1233,poly1233]

end Gap

open Finset
namespace Gap

def axis1239 (P t x : ℝ) :=
  x ∈ Set.Icc 0 P ∧ ∃ u : ℕ, 0 < u ∧ t=u*x

def shrink1239 (u : ℕ) (x : ℝ) := if u=0 then 0 else x

lemma shrinkEq1239 (u : ℕ) (x : ℝ) : (u:ℝ)*shrink1239 u x=u*x := by
  by_cases b : u=0 <;> simp [shrink1239,b]

lemma axisEq1239 (P x : ℝ) (u : ℕ) (hx : x ∈ Set.Icc (0:ℝ) P) :
    axis1239 P (u*shrink1239 u x) (shrink1239 u x) := by
  by_cases h : u=0
  · subst u
    refine ⟨?_,1,by decide,?_⟩
    · simp [shrink1239,hx.1.trans hx.2]
    · simp [shrink1239]
  · exact ⟨by simpa [shrink1239,h],u,Nat.pos_of_ne_zero h,rfl⟩

lemma shrinkIter1239 (u : ℕ) (x a : ℝ) :
    (act1181 (shrink1239 u x) a)^[u]=(act1181 x a)^[u] := by
  by_cases h : u=0 <;> simp [shrink1239,h]

lemma shrinkPay1239 (u : ℕ) (x a F G : ℝ) :
    (u*shrink1239 u x)*(a-shrink1239 u x)*(F+G*shrink1239 u x) = u*tax1226 F G x a := by
  by_cases h : u=0
  · simp [h]
  · simp only [shrink1239,if_neg h,tax1226]
    ring

lemma shrinkSq1239 (u : ℕ) (x : ℝ) :
    (u*shrink1239 u x)*shrink1239 u x = u*x^2 := by
  by_cases h : u=0 <;> simp [shrink1239,h,pow_two,mul_assoc]

end Gap

open Finset
namespace Gap

noncomputable def cap1240 (P : ℝ) (c d : ℕ) (M : Score1181) :=
  (act1181 P 0)^[d] ((act1181 P 1)^[c] M)

def major1240 (P R : ℝ) (M : Score1181) (h F G e z A : ℝ) (c d k : ℕ) :=
  ∀ t w x y : ℝ, axis1239 P t x → axis1239 P w y → (c+d:ℝ)*P+t+w=R →
    expr1238 k t w x y (cap1240 P c d M) + rem1235 k (t+w) A + h +
    (c*tax1226 F G P 1 + d*tax1226 F G P 0 + t*(1-x)*(F+G*x) + w*(0-y)*(F+G*y)) +
    z*((c+d:ℝ)*P^2+t*x+w*y)-e*(c*P+t)^2 < 0

lemma majorEq1240 {P R : ℝ} {M : Score1181} {h F G e z A : ℝ} {c d k : ℕ}
    (law : major1240 P R M h F G e z A c d k) (ha : 0 ≤ A) (hM : norm1234 M A)
    (hp : P ∈ Set.Icc (0:ℝ) (1/2)) (u v : ℕ)
    (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) P) (hy : y ∈ Set.Icc (0:ℝ) P)
    (s : (c+d:ℝ)*P+u*x+v*y=R) :
    (act1181 y 0)^[v] ((act1181 x 1)^[u] (cap1240 P c d M)) 0 0
      + h + (c*tax1226 F G P 1+d*tax1226 F G P 0+u*tax1226 F G x 1+v*tax1226 F G y 0)
      + z*((c+d:ℝ)*P^2+u*x^2+v*y^2) - e*(c*P+u*x)^2 < 0 := by
  have b := axisEq1239 P x u hx
  have g := axisEq1239 P y v hy
  have l := law _ _ _ _ b g (by rwa [shrinkEq1239,shrinkEq1239])
  have n : norm1234 (cap1240 P c d M) A :=
    iter1234 (iter1234 hM (.inr rfl) hp c) (.inl rfl) hp d
  have t := (abs_le.mp (cut1236 (shrink1239 u x) (shrink1239 v y) u v k ha n
    ⟨b.1.1,b.1.2.trans hp.2⟩ ⟨g.1.1,g.1.2.trans hp.2⟩)).2
  rw [exprEq1238,shrinkPay1239,shrinkPay1239,shrinkSq1239,shrinkSq1239] at l
  have he := Function.Commute.iterate_iterate (f := act1181 y 0) (g := act1181 x 1)
    (commute1215 y 0 x 1) v u (cap1240 P c d M)
  rw [he]
  unfold real1232 at t
  rw [shrinkIter1239,shrinkIter1239] at t
  simp only [shrinkEq1239] at l t
  linarith

end Gap

open Finset
namespace Gap

def check1241 (P R : ℝ) (M : Score1181) (h F G e z A : ℝ) (C : ℕ) :=
  ∀ c d : ℕ, c+d ≤ C → (c+d:ℝ)*P ≤ R → ∃ k, major1240 P R M h F G e z A c d k

lemma sufficient1241 {P R : ℝ} {M : Score1181} {h F G e z A : ℝ} {C : ℕ}
    (law : check1241 P R M h F G e z A C) (ha : 0 ≤ A) (hM : norm1234 M A)
    (hp : P ∈ Set.Icc (0:ℝ) (1/2)) (lt : R < (C+1:ℝ)*P) :
    simple1226 P R M h F G e z := by
  intro c d u v x hx y hy s
  have b : (c+d:ℝ)*P ≤ R := by
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) u) hx.1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) v) hy.1]
  have hcd : c+d ≤ C := by
    by_contra! h
    have e : (C+1:ℝ) ≤ (c+d:ℝ) := by exact_mod_cast h
    exact (not_lt.mpr ((mul_le_mul_of_nonneg_right e hp.1).trans b)) lt
  obtain ⟨k,g⟩ := law c d hcd b
  exact majorEq1240 g ha hM hp u v x y hx hy s

lemma matBound1241 (m : Fin 4) : norm1234 (mat1227 m) (100*(norm1207 m:ℝ)) := by
  intro i j
  obtain ⟨ha,h⟩ := bounds1207 m
  unfold mat1227 score1204
  split
  next => rw [abs_zero];positivity
  next no =>
    have l : (i:ℝ) ≤ 10 := by exact_mod_cast (show i ≤ 10 by omega)
    have r : (j:ℝ) ≤ 10 := by exact_mod_cast (show j ≤ 10 by omega)
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (i:ℝ)*j by positivity)]
    exact mul_le_mul (by nlinarith [mul_le_mul l r (Nat.cast_nonneg (α:=ℝ) j) (by norm_num)])
      (h _ _) (abs_nonneg _) (by norm_num)

end Gap

open Finset
namespace Gap

lemma top1242 {M : Score1181} {A a b : ℝ} (ha : 0 ≤ A) (h : norm1234 M A)
    (bit : a=0 ∨ a=1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    norm1234 (act1181 b a M) (3*A) := by
  intro i j
  have t := abs_le.mp (h i j)
  have l := abs_le.mp (h (i+1) j)
  have r := abs_le.mp (h i (j+1))
  have s := abs_le.mp (h (i+1) (j+1))
  have w : |act1181 1 a M i j| ≤ 3*A := by
    unfold act1181
    rcases bit with rfl|rfl <;> apply abs_le.mpr <;> constructor <;> linarith
  have u := mul_le_mul_of_nonneg_left w hb.1
  have v := mul_le_mul_of_nonneg_left (h i j) (sub_nonneg.mpr hb.2)
  rw [show act1181 b a M i j = (1-b)*M i j + b*act1181 1 a M i j by unfold act1181;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg (sub_nonneg.mpr hb.2)]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hb.2)]

def topCheck1242 (P lo hi : ℝ) (C : ℕ) (m : Fin 4) (F G E D H J : ℝ) :=
  ∀ b ∈ Set.Icc lo hi, ∀ a : ℝ, a=0 ∨ a=1 →
    check1241 P (1-b) (act1181 b a (mat1227 m)) (err1227 m+(a-b)*(E+J*b))
      (F+D*b) (G+H*b) 0 0 (3*(100*(norm1207 m:ℝ))) C

lemma topCheck1242_ok {P lo hi : ℝ} {C : ℕ} {m : Fin 4} {F G E D H J : ℝ}
    (law : topCheck1242 P lo hi C m F G E D H J) (hp : P ∈ Set.Icc (0:ℝ) (1/2))
    (hl : 0 ≤ lo) (hh : hi ≤ 1) (lt : 1-lo < (C+1:ℝ)*P) :
    peak1229 P lo hi m F G E D H J := by
  intro b hb a bit
  have r := (bounds1207 m).1
  exact sufficient1241 (law b hb a bit) (by positivity)
    (top1242 (by positivity) (matBound1241 m) bit ⟨hl.trans hb.1,hb.2.trans hh⟩) hp
    (by linarith [hb.1])

end Gap

open Finset
namespace Gap

def plain1243 (m : Fin 4) (F G e z N : ℝ) :=
  check1241 (1/5) 1 (mat1227 m) (err1227 m-N) F G e z (100*(norm1207 m:ℝ)) 5

def four1243 :=
  plain1243 0 (-201643020) (-567661670) 394403936 310001494 0 ∧
  plain1243 1 (-437457) (-1007968) 0 427258 31189 ∧
  topCheck1242 (3/10) (1/5) (3/10) 2 2 (-11434469000) 26474613000 2704583000
    6147903000 (-84540022000) (-18334487000) ∧
  topCheck1242 (1/2) (3/10) (103/200) 1 3 (-4808662000) 2888234000 (-1290405000)
    (-5084834000) 26381162000 1390405000

lemma plain1243_ok {m : Fin 4} {F G e z N : ℝ} (law : plain1243 m F G e z N) :
    simple1226 (1/5) 1 (mat1227 m) (err1227 m-N) F G e z := by
  have ha := (bounds1207 m).1
  exact sufficient1241 law (by positivity) (matBound1241 m) (by constructor <;> norm_num) (by norm_num)

lemma four1243_ok (law : four1243) : light1227 ∧ bands1229 := by
  obtain ⟨a,b,c,d⟩ := law
  refine ⟨⟨plain1243_ok a,plain1243_ok b⟩,?_,?_⟩
  · apply topCheck1242_ok c <;> norm_num [Set.mem_Icc]
  · apply topCheck1242_ok d <;> norm_num [Set.mem_Icc]

end Gap

open Finset
namespace Gap

def packed1249 (k n : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ range n, f i * (2^(k+1))^i

lemma split1249 (k n : ℕ) (f : ℕ → ℕ) :
    packed1249 k (n+1) f = f 0 + 2^(k+1)*packed1249 k n (fun i => f (i+1)) := by
  unfold packed1249
  rw [sum_range_succ',add_comm,pow_zero,mul_one,mul_sum]
  exact congrArg (f 0 + ·) (sum_congr rfl fun i _ => by rw [pow_succ];ring)

lemma bit1249 (k n i : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < 2^(k+1)) (hi : i < n) :
    (packed1249 k n f).testBit (k+i*(k+1))=(f i).testBit k := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [split1249]
    cases i with
    | zero =>
      have h := Nat.testBit_mod_two_pow (f 0+2^(k+1)*packed1249 k n (fun i => f (i+1))) (k+1) k
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0 (by omega)),
        Nat.lt_succ_self,decide_true,Bool.true_and] at h
      simpa using h.symm
    | succ i =>
      rw [Nat.succ_mul,← add_assoc,Nat.testBit_add,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (hf 0 (by omega)),zero_add]
      exact ih i _ (fun j hj => hf (j+1) (by omega)) (by omega)

lemma sign1249 (k n : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < 2^(k+1))
    (ok : packed1249 k n f &&& packed1249 k n (fun _ => 2^k) = packed1249 k n (fun _ => 2^k)) :
    ∀ i < n, 2^k ≤ f i := by
  intro i hi
  have t := congrArg (fun x : ℕ => x.testBit (k+i*(k+1))) ok
  have p : 2^k < (2:ℕ)^(k+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^k := by positivity
    omega
  change (_ &&& _ : ℕ).testBit _ = _ at t
  rw [Nat.testBit_and,bit1249 k n i f hf hi,bit1249 k n i _ (fun _ _ => p) hi] at t
  by_contra! h
  simp [Nat.testBit_lt_two_pow h,Nat.testBit_eq_decide_div_mod_eq] at t

end Gap

open Finset
namespace Gap

def mask1251 (k n : ℕ) := 2^k*((((2:ℕ)^(k+1))^n-1)/(2^(k+1)-1))

lemma maskEq1251 (k n : ℕ) : mask1251 k n=packed1249 k n (fun _ => 2^k) := by
  have t : 2 ≤ (2:ℕ)^(k+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^k := by positivity
    omega
  unfold mask1251 packed1249
  rw [← Nat.geomSum_eq t,mul_sum]

def signed1251 (k n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range n, f i * ((2:ℤ)^(k+1))^i

def pass1251 (k n : ℕ) (z : ℤ) :=
  ((z+mask1251 k n).toNat &&& mask1251 k n) = mask1251 k n

theorem signs1251 {k n : ℕ} (f : ℕ → ℤ) (small : ∀ i < n, |f i| < (2:ℤ)^k)
    (ok : pass1251 k n (signed1251 k n f)) : ∀ i < n, 0 ≤ f i := by
  let g := fun i => (f i+2^k).toNat
  have eq (i) (hi : i < n) : (g i:ℤ) = f i+2^k :=
    Int.toNat_of_nonneg (by have := abs_lt.mp (small i hi);omega)
  have bd (i) (hi : i < n) : g i < 2^(k+1) := by
    have := abs_lt.mp (small i hi)
    have h : (g i:ℤ)<2^(k+1) := by rw [eq i hi,pow_succ];omega
    exact_mod_cast h
  have h : (packed1249 k n g:ℤ) = signed1251 k n f + packed1249 k n (fun _ => 2^k) := by
    unfold packed1249 signed1251
    push_cast
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [eq i (mem_range.mp hi),add_mul]
  unfold pass1251 at ok
  rw [maskEq1251,← h,Int.toNat_natCast] at ok
  intro i hi
  have z : (2:ℤ)^k ≤ g i := by exact_mod_cast sign1249 k n g bd ok i hi
  rw [eq i hi] at z
  omega

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I]

def chunk1252 (i : I → ℕ) (f : I → ℤ) (j : ℕ) :=
  ∑ t ∈ univ.filter (fun t => i t=j),f t

lemma sum1252 {R : Type} [CommRing R] (n : ℕ) (i : I → ℕ) (f : I → ℤ)
    (bound : ∀ t, i t<n) (g : ℕ → R) :
    (∑ t, (f t:R)*g (i t)) = ∑ j ∈ range n, (chunk1252 i f j:R)*g j := by
  simp only [chunk1252, Int.cast_sum,sum_mul,sum_filter]
  rw [sum_comm (s:=range n)]
  exact sum_congr rfl fun t _ => by simp [ite_mul,bound t]

lemma coeff1252 (k : ℕ) (i : I → ℕ) (f : I → ℤ)
    (small : ∑ t, |f t| < (2:ℤ)^k) (j : ℕ) : |chunk1252 i f j| < (2:ℤ)^k :=
  (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => abs_nonneg _)).trans_lt small)

lemma group1252 {k n : ℕ} (i : I → ℕ) (f : I → ℤ) (bound : ∀ t,i t<n)
    (small : ∑ t, |f t| < (2:ℤ)^k) (ok : pass1251 k n (∑ t, f t*((2:ℤ)^(k+1))^(i t)))
    (g : ℕ → ℝ) (pos : ∀ j, 0 ≤ g j) : 0 ≤ ∑ t, (f t:ℝ)*g (i t) := by
  have eq := sum1252 n i f bound (fun j => ((2:ℤ)^(k+1))^j)
  simp only [Int.cast_id] at eq
  rw [eq] at ok
  have z := signs1251 (k:=k) (n:=n) (chunk1252 i f) (fun j _ => coeff1252 k i f small j) ok
  rw [sum1252 n i f bound g]
  exact sum_nonneg fun j m => mul_nonneg (by exact_mod_cast z j (mem_range.mp m)) (pos j)

end Gap

open Finset
namespace Gap

abbrev Powers1253 := Fin 4 → ℕ
abbrev Point1253 := Fin 4 → ℝ

def index1253 (s i : Powers1253) := ∑ j,s j*i j

noncomputable def mon1253 (p : Point1253) (d i : Powers1253) :=
  ∏ j,p j^(i j)*(1-p j)^(d j-i j)

def format1253 (s d : Powers1253) (n : ℕ) :=
  (∀ i ≤ d,index1253 s i < n) ∧ Set.InjOn (index1253 s) (Set.Iic d)

lemma monPos1253 {p : Point1253} (hp : ∀ j,p j ∈ Set.Icc (0:ℝ) 1) (d i : Powers1253) :
    0 ≤ mon1253 p d i :=
  prod_nonneg fun j _ => mul_nonneg (pow_nonneg (hp j).1 _) (pow_nonneg (sub_nonneg.mpr (hp j).2) _)

lemma monMul1253 (p : Point1253) {d e i j : Powers1253} (a : i ≤ d) (b : j ≤ e) :
    mon1253 p (d+e) (i+j)=mon1253 p d i * mon1253 p e j := by
  unfold mon1253
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  simp only [Pi.add_apply,show d k+e k-(i k+j k)=d k-i k+(e k-j k) by
    have ha : i k ≤ d k := a k;have hb : j k ≤ e k := b k;omega,pow_add]
  ring

lemma lift1253 {s d : Powers1253} {n : ℕ} (f : format1253 s d n)
    {p : Point1253} (hp : ∀ j,p j ∈ Set.Icc (0:ℝ) 1) :
    ∃ g : ℕ → ℝ, (∀ j,0 ≤ g j) ∧ ∀ i ≤ d,g (index1253 s i)=mon1253 p d i := by
  classical
  let g := fun j => if h : ∃ i ≤ d,index1253 s i=j then mon1253 p d h.choose else 0
  refine ⟨g,fun j => ?_,fun i hi => ?_⟩
  · unfold g
    split
    · exact monPos1253 hp _ _
    · exact le_rfl
  · have h : ∃ u ≤ d,index1253 s u=index1253 s i := ⟨i,hi,rfl⟩
    unfold g
    rw [dif_pos h,f.2 h.choose_spec.1 hi h.choose_spec.2]

end Gap

open Finset
namespace Gap

abbrev Code1254 := ℤ × ℤ

def enc1254 (k : ℕ) (s : Powers1253) (p : Point1253) (d : Powers1253)
    (a : Code1254) (x : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (i : I → Powers1253) (f : I → ℤ),
    (∀ t,i t ≤ d) ∧ (∑ t,|f t|) ≤ a.2 ∧
    a.1=(∑ t,f t*((2:ℤ)^(k+1))^(index1253 s (i t))) ∧
    x=(∑ t,(f t:ℝ)*mon1253 p d (i t))

variable {k n : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

theorem certify1254 (fmt : format1253 s d n) (hp : ∀ j,p j ∈ Set.Icc (0:ℝ) 1)
    (h : enc1254 k s p d a x) (bd : a.2 < 2^k) (ok : pass1251 k n a.1) : 0 ≤ x := by
  obtain ⟨I,inst,i,f,lo,small,val,out⟩ := h
  obtain ⟨g,pos,eq⟩ := lift1253 fmt hp
  rw [val] at ok
  have t := group1252 (fun t => index1253 s (i t)) f (fun t => fmt.1 _ (lo t))
    (small.trans_lt bd) ok g pos
  rw [out]
  simpa only [fun t => eq _ (lo t)] using t

lemma plus1254 (h : enc1254 k s p d a x) (g : enc1254 k s p d b y) :
    enc1254 k s p d (a+b) (x+y) := by
  obtain ⟨I,ii,i,f,l,u,m,r⟩ := h
  obtain ⟨J,jj,j,t,o,v,w,z⟩ := g
  refine ⟨I ⊕ J,inferInstance,Sum.elim i j,Sum.elim f t,?_,?_,?_,?_⟩
  · rintro (a|b)
    · exact l a
    · exact o b
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Prod.snd_add] using add_le_add u v
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Prod.fst_add,m,w]
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,r,z]

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

lemma times1255 (h : enc1254 k s p d a x) (g : enc1254 k s p e b y) :
    enc1254 k s p (d+e) (a*b) (x*y) := by
  obtain ⟨I,ii,i,f,l,u,m,r⟩ := h
  obtain ⟨J,jj,j,t,o,v,w,z⟩ := g
  refine ⟨I × J,inferInstance,fun q => i q.1+j q.2,fun q => f q.1*t q.2,
    fun q => add_le_add (l _) (o _),?_,?_,?_⟩
  · have hn : 0 ≤ ∑ j, |t j| := sum_nonneg fun _ _ => abs_nonneg _
    have ha : 0 ≤ a.2 := le_trans (sum_nonneg fun _ _ => abs_nonneg _) u
    simpa only [Fintype.sum_prod_type,abs_mul,Prod.snd_mul,sum_mul_sum] using mul_le_mul u v hn ha
  · rw [Prod.fst_mul,m,w,sum_mul_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [index1253,Pi.add_apply,mul_add,sum_add_distrib,pow_add]
    ring
  · rw [r,z,sum_mul_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [monMul1253 p (l a) (o b),Int.cast_mul]
    ring

def term1255 (k : ℕ) (s i : Powers1253) (z : ℤ) : Code1254 :=
  (z*((2:ℤ)^(k+1))^(index1253 s i), |z|)

lemma termEnc1255 (k : ℕ) (s : Powers1253) (p : Point1253) {d i : Powers1253}
    (hi : i ≤ d) (z : ℤ) :
    enc1254 k s p d (term1255 k s i z) (z*mon1253 p d i) := by
  refine ⟨Unit,inferInstance,fun _ => i,fun _ => z,fun _ => hi,?_,?_,?_⟩ <;> simp [term1255]

def lit1255 (z : ℤ) : Code1254 := (z,|z|)

lemma litEnc1255 (k : ℕ) (s : Powers1253) (p : Point1253) (z : ℤ) :
    enc1254 k s p 0 (lit1255 z) (z:ℝ) := by
  simpa [term1255,lit1255,mon1253,index1253] using
    termEnc1255 k s p (le_refl (0:Powers1253)) z

end Gap

open Finset
namespace Gap

def strides1262 (d : Powers1253) : Powers1253 :=
  ![1, d 0+1, (d 0+1)*(d 1+1), (d 0+1)*(d 1+1)*(d 2+1)]

def width1262 (d : Powers1253) := (d 0+1)*(d 1+1)*(d 2+1)*(d 3+1)

lemma unique1262 {i j a b n : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (e : i+(n+1)*a=j+(n+1)*b) : i=j ∧ a=b := by
  have t := congrArg (· % (n+1)) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show i < n+1 by omega),
    Nat.mod_eq_of_lt (show j < n+1 by omega)] at t
  subst j
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel e)⟩

lemma index1262 (d i : Powers1253) : index1253 (strides1262 d) i =
    i 0+(d 0+1)*(i 1+(d 1+1)*(i 2+(d 2+1)*i 3)) := by
  simp [index1253,strides1262,Fin.sum_univ_succ]
  ring

lemma format1262 (d : Powers1253) : format1253 (strides1262 d) d (width1262 d) := by
  constructor
  · intro i hi
    have le : index1253 (strides1262 d) i ≤ index1253 (strides1262 d) d :=
      sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hi k)
    apply lt_of_le_of_lt le
    rw [index1262]
    unfold width1262
    exact Nat.lt_of_succ_le (by apply le_of_eq;rw [Nat.succ_eq_add_one];ring)
  · intro i hi j hj e
    change i ≤ d at hi
    change j ≤ d at hj
    rw [index1262,index1262] at e
    obtain ⟨a,u⟩ := unique1262 (hi 0) (hj 0) e
    obtain ⟨b,v⟩ := unique1262 (hi 1) (hj 1) u
    obtain ⟨c,w⟩ := unique1262 (hi 2) (hj 2) v
    funext k
    fin_cases k
    · exact a
    · exact b
    · exact c
    · exact w

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def unit1263 (i : Fin 4) : Powers1253 := fun j => if j=i then 1 else 0

def seg1263 (k : ℕ) (s : Powers1253) (i : Fin 4) (l h : ℤ) : Code1254 :=
  (l+h*((2:ℤ)^(k+1))^(s i), |l|+|h|)

lemma dir1263 (k : ℕ) (s : Powers1253) (p : Point1253) (i : Fin 4) (l h : ℤ) :
    enc1254 k s p (unit1263 i) (seg1263 k s i l h) ((1-p i)*l+p i*h) := by
  have a : mon1253 p (unit1263 i) 0=1-p i := by
    unfold mon1253
    rw [prod_eq_single i]
    · simp [unit1263]
    · intro j _ hj
      simp [unit1263,hj]
    · simp
  have b : mon1253 p (unit1263 i) (unit1263 i)=p i := by
    unfold mon1253
    rw [prod_eq_single i]
    · simp [unit1263]
    · intro j _ hj
      simp [unit1263,hj]
    · simp
  have m : (0:Powers1253) ≤ unit1263 i := fun j => Nat.zero_le _
  have g := plus1254 (termEnc1255 k s p m l) (termEnc1255 k s p (le_refl _) h)
  rw [a,b,mul_comm (l:ℝ),mul_comm (h:ℝ)] at g
  have e : index1253 s (unit1263 i)=s i := by simp [index1253,unit1263]
  have z : index1253 s 0=0 := by simp [index1253]
  simpa only [term1255,e,z,pow_zero,mul_one,Prod.mk_add_mk,seg1263] using g

lemma pow1263 (h : enc1254 k s p d a x) (n : ℕ) :
    enc1254 k s p (n • d) (a^n) (x^n) := by
  induction n with
  | zero =>
    rw [zero_smul,pow_zero,pow_zero]
    simpa [lit1255,show (1:Code1254)=(1,1) from rfl] using litEnc1255 k s p 1
  | succ n ih =>
    rw [succ_nsmul,pow_succ,pow_succ]
    exact times1255 ih h

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

lemma zero1264 (k : ℕ) (s d : Powers1253) (p : Point1253) :
    enc1254 k s p d 0 0 := by
  refine ⟨Empty,inferInstance,fun _ => d,fun _ => 0,fun _ => le_rfl,?_,?_,?_⟩ <;> simp

lemma scale1264 (c : ℤ) (h : enc1254 k s p d a x) :
    enc1254 k s p d (lit1255 c*a) ((c:ℝ)*x) := by
  simpa only [zero_add] using times1255 (litEnc1255 k s p c) h

def pad1264 (k : ℕ) (s : Powers1253) (j : Fin 4) (m n : ℕ) (a : Code1254) :=
  a*seg1263 k s j 1 1^(n-m)

lemma raise1264 {j : Fin 4} {m n : ℕ} (le : m ≤ n) (h : enc1254 k s p (m • unit1263 j) a x) :
    enc1254 k s p (n • unit1263 j) (pad1264 k s j m n a) x := by
  have t := times1255 h (pow1263 (dir1263 k s p j 1 1) (n-m))
  rw [← add_smul,Nat.add_sub_of_le le,show (1-p j)*(↑(1:ℤ):ℝ)+p j*(↑(1:ℤ):ℝ)=1 by simp,one_pow,mul_one] at t
  exact t

def poly1264 (k : ℕ) (s : Powers1253) (j : Fin 4) (T l h : ℤ) : ℕ → Code1254
  | 0 => 1
  | i+1 => poly1264 k s j T l h i * seg1263 k s j (T-i*l) (T-i*h)

lemma prod1264 (k : ℕ) (s : Powers1253) (p : Point1253) (j : Fin 4) (T l h : ℤ) (m : ℕ) :
    enc1254 k s p (m • unit1263 j) (poly1264 k s j T l h m)
      (∏ i ∈ range m, ((T:ℝ)-i*((1-p j)*l+p j*h))) := by
  induction m with
  | zero =>
    rw [prod_range_zero,zero_smul,poly1264]
    simpa [lit1255,show (1:Code1254)=(1,1) from rfl] using litEnc1255 k s p 1
  | succ m ih =>
    rw [prod_range_succ,poly1264,succ_nsmul]
    have t := times1255 ih (dir1263 k s p j (T-m*l) (T-m*h))
    convert t using 2
    push_cast
    ring

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def prodCode1265 (k : ℕ) (s : Powers1253) (j : Fin 4) (T l h : ℤ) (m n : ℕ) :=
  pad1264 k s j m n (poly1264 k s j T l h m)

lemma coeff1265 (k : ℕ) (s : Powers1253) (p : Point1253) (j : Fin 4) (T l h : ℤ) (m n : ℕ)
    (le : m ≤ n) (r : ℝ) (hr : (1-p j)*l+p j*h=(T:ℝ)*r) :
    enc1254 k s p (n • unit1263 j) (prodCode1265 k s j T l h m n)
      ((T:ℝ)^m*m.factorial*factor1238 1 r m) := by
  have t := raise1264 le (prod1264 k s p j T l h m)
  simp_rw [hr,show ∀ i : ℕ,(T:ℝ)-i*(T*r)=T*(1-i*r) by intro;ring,prod_mul_distrib,
    prod_const,card_range] at t
  unfold factor1238
  have hf : (0:ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  unfold prodCode1265
  rw [mul_assoc, mul_div_cancel₀ _ hf.ne']
  exact t

lemma normFactor1265 (t r : ℝ) (i : ℕ) :
    factor1238 t (t*r) i = t^i*factor1238 1 r i := by
  unfold factor1238
  simp_rw [show ∀ a : ℕ,t-a*(t*r)=t*(1-a*r) by intro;ring,prod_mul_distrib,prod_const,card_range]
  ring

lemma axis1265 {P t x : ℝ} (h : axis1239 P t x) (T : ℕ) (hT : 0 < T) :
    ∃ r : ℝ, x=t*r ∧ 0 ≤ t ∧ (r ∈ Set.Icc (0:ℝ) (1/T) ∨ ∃ u : ℕ, 0 < u ∧ u < T ∧ r=1/u) := by
  obtain ⟨hx,u,hu,e⟩ := h
  have p : (0:ℝ)<u := by exact_mod_cast hu
  have a : (0:ℝ)<T := by exact_mod_cast hT
  subst t
  refine ⟨1/u,by field_simp,mul_nonneg p.le hx.1,?_⟩
  rcases le_or_gt T u with h|h
  · exact .inl ⟨by positivity,one_div_le_one_div_of_le a (by exact_mod_cast h)⟩
  exact .inr ⟨u,hu,h,rfl⟩

end Gap

open Finset
namespace Gap

noncomputable def tri1268 (t w : ℝ) (f : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range n, ∑ i ∈ range (n-j), t^i*w^j*f i j

noncomputable def diag1268 (t w : ℝ) (f : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range (n+1),t^(n-j)*w^j*f (n-j) j

lemma grow1268 (t w : ℝ) (f : ℕ → ℕ → ℝ) (n : ℕ) :
    tri1268 t w f (n+1) = tri1268 t w f n + diag1268 t w f n := by
  unfold tri1268 diag1268
  rw [sum_range_succ,sum_range_succ (f:=fun j => t^(n-j)*w^j*f (n-j) j),
    ← add_assoc,← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun j m => ?_
    have : j<n := mem_range.mp m
    rw [show n+1-j=n-j+1 by omega,sum_range_succ]
  · simp

lemma row1268 (t w : ℝ) (f : ℕ → ℕ → ℝ) (n : ℕ) :
    diag1268 t w f (n+1) =
    t*diag1268 t w (fun i j => f (i+1) j) n + w^(n+1)*f 0 (n+1) := by
  unfold diag1268
  rw [sum_range_succ,mul_sum]
  congr 1
  · refine sum_congr rfl fun j m => ?_
    have := mem_range.mp m
    rw [show n+1-j=n-j+1 by omega,pow_succ]
    ring
  · simp

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def row1269 (T W : Code1254) (f : ℕ → ℕ → Code1254) : ℕ → ℕ → Code1254
  | 0,i => f i 0
  | n+1,i => T*row1269 T W f n (i+1) + W^(n+1)*f i (n+1)

def tri1269 (T W H : Code1254) (f : ℕ → ℕ → Code1254) : ℕ → Code1254
  | 0 => f 0 0
  | n+1 => H*tri1269 T W H f n + row1269 T W f (n+1) 0

lemma rowEnc1269 {T W : Code1254} {t w : ℝ} (ht : enc1254 k s p e T t)
    (hw : enc1254 k s p e W w) {f : ℕ → ℕ → Code1254} {g : ℕ → ℕ → ℝ}
    (n i : ℕ) (h : ∀ a b, a+b ≤ n → enc1254 k s p d (f (i+a) b) (g (i+a) b)) :
    enc1254 k s p (n • e + d) (row1269 T W f n i)
      (diag1268 t w (fun a b => g (i+a) b) n) := by
  induction n generalizing i with
  | zero =>
    simpa [row1269,diag1268] using h 0 0 le_rfl
  | succ n ih =>
    rw [row1269,row1268]
    have r := ih (i+1) (fun a b l => by rw [add_assoc,add_comm 1];exact h _ _ (by omega))
    have l := times1255 ht r
    rw [← add_assoc,add_comm e,← succ_nsmul] at l
    have right := times1255 (pow1263 hw (n+1)) (h 0 (n+1) (by omega))
    simp only [add_zero] at right
    simp only [add_assoc,add_comm 1] at l
    exact plus1254 l right

lemma triEnc1269 {T W H : Code1254} {t w : ℝ} (ht : enc1254 k s p e T t)
    (hw : enc1254 k s p e W w) (hh : enc1254 k s p e H 1)
    {f : ℕ → ℕ → Code1254} {g : ℕ → ℕ → ℝ}
    (n : ℕ) (h : ∀ i j, i+j ≤ n → enc1254 k s p d (f i j) (g i j)) :
    enc1254 k s p (n • e + d) (tri1269 T W H f n) (tri1268 t w g (n+1)) := by
  induction n with
  | zero => simpa [tri1269,tri1268] using h 0 0 le_rfl
  | succ n ih =>
    rw [tri1269,grow1268 t w g (n+1)]
    have l := times1255 hh (ih (fun i j m => h i j (by omega)))
    rw [one_mul,← add_assoc,add_comm e,← succ_nsmul] at l
    apply plus1254 l
    simpa only [zero_add] using rowEnc1269 (f:=f) (g:=g) ht hw (n+1) 0 (by simpa using h)

end Gap

open Finset
namespace Gap

abbrev Table1270 := ℕ → ℕ → ℤ

def table1270 (m : Fin 4) : Table1270 := fun i j =>
  if 10 < i ∨ 10 < j then 0 else (i:ℤ)*j*matrix1200 m (clip1201 i) (clip1201 j)

def ref1270 (Z : Table1270) (M : Score1181) (D : ℝ) :=
  ∀ i j,(Z i j:ℝ)=D*M i j

lemma tableEq1270 (m : Fin 4) : ref1270 (table1270 m) (mat1227 m) 1 := by
  intro i j
  simp [table1270,mat1227,score1204,apply_ite Int.cast]

def step1270 (b : Bool) (Z : Table1270) : Table1270 :=
  if b then fun i j => Z (i+1) (j+1)-Z i j
  else fun i j => Z (i+1) j+Z i (j+1)-2*Z i j

lemma stepEq1270 {Z : Table1270} {M : Score1181} {D : ℝ} (h : ref1270 Z M D)
    (b : Bool) : ref1270 (step1270 b Z) (delta1232 (if b then 1 else 0) M) D := by
  intro i j
  unfold ref1270 at h
  cases b <;> simp [step1270,delta1232,h] <;> ring

def iter1270 (b : Bool) (Z : Table1270) : ℕ → Table1270
  | 0 => Z
  | n+1 => step1270 b (iter1270 b Z n)

lemma iterEq1270 {Z : Table1270} {M : Score1181} {D : ℝ} (h : ref1270 Z M D)
    (b : Bool) (n : ℕ) :
    ref1270 (iter1270 b Z n) ((delta1232 (if b then 1 else 0))^[n] M) D := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iter1270,Function.iterate_succ_apply']
    exact stepEq1270 ih b

def diff1270 (Z : Table1270) (i j : ℕ) :=
  iter1270 true (iter1270 false Z j) i 0 0

lemma diffEq1270 {Z : Table1270} {M : Score1181} {D : ℝ} (h : ref1270 Z M D)
    (i j : ℕ) :
    (diff1270 Z i j:ℝ)=D*(delta1232 1)^[i] ((delta1232 0)^[j] M) 0 0 :=
  iterEq1270 (iterEq1270 h false j) true i 0 0

end Gap

open Finset
namespace Gap

def mass1272 (n T R : ℕ) := (n+1).factorial*(T*R)^n

def factor1272 (n T R i j : ℕ) :=
  mass1272 n T R / ((i.factorial*j.factorial)*(T*R)^(i+j))

lemma factorEq1272 (n T R i j : ℕ) (l : i+j ≤ n) :
    (factor1272 n T R i j:ℝ)*(T^i*(i.factorial:ℝ))*(T^j*(j.factorial:ℝ))*
    ((R:ℝ)^i*(R:ℝ)^j) = mass1272 n T R := by
  have h : (i.factorial*j.factorial)*(T*R)^(i+j) ∣ mass1272 n T R :=
    mul_dvd_mul ((Nat.factorial_mul_factorial_dvd_factorial_add i j).trans
      (Nat.factorial_dvd_factorial (by omega))) (pow_dvd_pow _ l)
  have e : factor1272 n T R i j*((i.factorial*j.factorial)*(T*R)^(i+j))=mass1272 n T R :=
    Nat.div_mul_cancel h
  have z := congrArg (Nat.cast : ℕ → ℝ) e
  push_cast at z
  rw [← z,mul_pow,pow_add,pow_add]
  ring

lemma expr1272 (n : ℕ) (t w u v : ℝ) (M : Score1181) :
    tri1268 t w (fun i j => factor1238 1 u i * factor1238 1 v j *
      (delta1232 1)^[i] ((delta1232 0)^[j] M) 0 0) n =
    expr1238 n t w (t*u) (w*v) M := by
  unfold tri1268 expr1238
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [normFactor1265,normFactor1265];ring

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def ser1273 (n T R : ℕ) (Z : Table1270) (U V : ℕ → Code1254) (L W H : Code1254) :=
  tri1269 L W H (fun i j => lit1255 ((factor1272 n T R i j:ℤ)*diff1270 Z i j) *
    (U i * V j)) n

def basis1273 (k : ℕ) (s : Powers1253) (p : Point1253) (d : Powers1253)
    (n T : ℕ) (U : ℕ → Code1254) (u : ℝ) :=
  ∀ i ≤ n, enc1254 k s p d (U i) ((T:ℝ)^i*(i.factorial:ℝ)*factor1238 1 u i)

lemma serEq1273 {n T R : ℕ} {Z : Table1270} {M : Score1181} {D : ℝ}
    {U V : ℕ → Code1254} {L W H : Code1254} {t w u v : ℝ} {a b : Powers1253}
    (ref : ref1270 Z M D)
    (hu : basis1273 k s p a n T U u) (hv : basis1273 k s p b n T V v)
    (hl : enc1254 k s p e L (R*t)) (hw : enc1254 k s p e W (R*w)) (hh : enc1254 k s p e H 1) :
    enc1254 k s p (n • e + (a+b)) (ser1273 n T R Z U V L W H)
      (mass1272 n T R*D*expr1238 (n+1) t w (t*u) (w*v) M) := by
  let g := fun i j => ((factor1272 n T R i j:ℤ)*diff1270 Z i j:ℤ)*
    (((T:ℝ)^i*(i.factorial:ℝ)*factor1238 1 u i)*
      ((T:ℝ)^j*(j.factorial:ℝ)*factor1238 1 v j))
  have a1 := triEnc1269 (g:=g) (f:=fun i j => lit1255 ((factor1272 n T R i j:ℤ)*diff1270 Z i j) *
    (U i * V j)) hl hw hh n (fun i j m => scale1264 _ (times1255 (hu i (by omega)) (hv j (by omega))))
  unfold ser1273
  convert a1 using 1
  rw [← expr1272]
  unfold tri1268
  rw [mul_sum]
  refine sum_congr rfl fun j mj => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i mi => ?_
  have h : i+j ≤ n := by simp only [mem_range] at *;omega
  unfold g
  simp only [Int.cast_mul,Int.cast_natCast,diffEq1270 ref,mul_pow]
  rw [← factorEq1272 n T R i j h]
  ring

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def cubic1274 (t w A B C D E F : ℝ) :=
  A+t*B+t^2*C+w^2*D+t^3*E+w^3*F

def aux1274 (n : ℕ) (L W H A B C D E F : Code1254) :=
  H^(n-3) * (H*(H*(H*A+L*B)+(L^2*C+W^2*D))+(L^3*E+W^3*F))

lemma auxEq1274 {n : ℕ} (ge : 3 ≤ n) {L W H A B C D E F : Code1254}
    {t w o r u v l m : ℝ}
    (hl : enc1254 k s p e L t) (hw : enc1254 k s p e W w) (hh : enc1254 k s p e H 1)
    (ha : enc1254 k s p d A o) (hb : enc1254 k s p d B r)
    (hc : enc1254 k s p d C u) (hd : enc1254 k s p d D v)
    (he : enc1254 k s p d E l) (hf : enc1254 k s p d F m) :
    enc1254 k s p (n • e + d) (aux1274 n L W H A B C D E F) (cubic1274 t w o r u v l m) := by
  have x := plus1254 (times1255 hh ha) (times1255 hl hb)
  have y := times1255 hh x
  rw [← add_assoc,← two_nsmul] at y
  have z := times1255 hh (plus1254 y (plus1254 (times1255 (pow1263 hl 2) hc)
    (times1255 (pow1263 hw 2) hd)))
  rw [← add_assoc,add_comm e,← succ_nsmul] at z
  have j := times1255 (pow1263 hh (n-3)) (plus1254 z (plus1254
    (times1255 (pow1263 hl 3) he) (times1255 (pow1263 hw 3) hf)))
  rw [← add_assoc,← add_smul, Nat.sub_add_cancel ge] at j
  simp only [one_pow,one_mul] at j
  unfold aux1274 cubic1274
  convert j using 1
  ring

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def blocks1275 (k : ℕ) (s : Powers1253) (p : Point1253) (d : Powers1253)
    (n T : ℕ) (U X : ℕ → Code1254) (u : ℝ) :=
  basis1273 k s p d n T U u ∧ ∀ i ≤ 2,enc1254 k s p d (X i) ((T*u)^i)

def corr1275 (n : ℕ) (L W H : Code1254) (X Y : ℕ → Code1254)
    (a b c d e f : ℤ) :=
  let Z := X 0*Y 0
  aux1274 n L W H (lit1255 a*Z) (lit1255 b*Z)
    (lit1255 c*(X 1*Y 0)+lit1255 f*Z) (lit1255 d*(X 0*Y 1))
    (lit1255 e*(X 2*Y 0)) (lit1255 e*(X 0*Y 2))

def charge1275 (t w u v : ℝ) (a b c d e f : ℤ) :=
  cubic1274 t w a b (c*u+f) (d*v) (e*u^2) (e*v^2)

lemma corrEq1275 {n T : ℕ} (ge : 3 ≤ n)
    {X Y U V : ℕ → Code1254} {L W H : Code1254} {t w u v : ℝ} {a b : Powers1253}
    (hu : blocks1275 k s p a n T U X u) (hv : blocks1275 k s p b n T V Y v)
    (hl : enc1254 k s p e L t) (hw : enc1254 k s p e W w) (hh : enc1254 k s p e H 1)
    (A B C D E F : ℤ) :
    enc1254 k s p (n • e + (a+b)) (corr1275 n L W H X Y A B C D E F)
      (charge1275 t w (T*u) (T*v) A B C D E F) := by
  have g (i j) (l : i ≤ 2) (r : j ≤ 2) := times1255 (hu.2 i l) (hv.2 j r)
  have z := g 0 0 (by decide) (by decide)
  have h := auxEq1274 ge hl hw hh (scale1264 A z) (scale1264 B z)
    (plus1254 (scale1264 C (g 1 0 (by decide) (by decide))) (scale1264 F z))
    (scale1264 D (g 0 1 (by decide) (by decide)))
    (scale1264 E (g 2 0 (by decide) (by decide)))
    (scale1264 E (g 0 2 (by decide) (by decide)))
  simpa only [corr1275,charge1275,pow_zero,pow_one,mul_one,one_mul] using h

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def vec1276 (k : ℕ) (s : Powers1253) (j : Fin 4) (n T : ℕ) (l h : ℤ) (i : ℕ) :=
  prodCode1265 k s j T l h i n

def pow1276 (k : ℕ) (s : Powers1253) (j : Fin 4) (n : ℕ) (l h : ℤ) (i : ℕ) :=
  pad1264 k s j i n (seg1263 k s j l h ^ i)

lemma bank1276 (k : ℕ) (s : Powers1253) (p : Point1253) (j : Fin 4) (n T : ℕ)
    (l h : ℤ) (hn : 2 ≤ n) (r : ℝ) (hr : (1-p j)*l+p j*h=(T:ℝ)*r) :
    blocks1275 k s p (n • unit1263 j) n T (vec1276 k s j n T l h)
      (pow1276 k s j n l h) r := by
  constructor
  · intro i hi
    have hh := coeff1265 k s p j T l h i n hi r (by simpa using hr)
    simpa only [Int.cast_natCast,vec1276] using hh
  intro i hi
  rw [← hr]
  exact raise1264 (hi.trans hn) (pow1263 (dir1263 k s p j l h) i)

def accept1276 (k n : ℕ) (a : Code1254) : Prop :=
  a.2 < 2^k ∧ pass1251 k n a.1

lemma valid1276 {n : ℕ} (fmt : format1253 s d n) (hp : ∀ j,p j ∈ Set.Icc (0:ℝ) 1)
    (h : enc1254 k s p d a x) (ok : accept1276 k n a) : 0 ≤ x :=
  certify1254 fmt hp h ok.1 ok.2

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def total1277 (n T R : ℕ) (Z : Table1270) (U V X Y : ℕ → Code1254)
    (L W H : Code1254) (m A B C D E F : ℤ) :=
  lit1255 m * ser1273 n T R Z U V L W H + corr1275 n L W H X Y A B C D E F

lemma totalEq1277 {n T R : ℕ} (ge : 3 ≤ n) {Z : Table1270} {M : Score1181} {J : ℝ}
    {X Y U V : ℕ → Code1254} {L W H : Code1254} {t w u v : ℝ} {a b : Powers1253}
    (ref : ref1270 Z M J)
    (hu : blocks1275 k s p a n T U X u) (hv : blocks1275 k s p b n T V Y v)
    (hl : enc1254 k s p e L (R*t)) (hw : enc1254 k s p e W (R*w)) (hh : enc1254 k s p e H 1)
    (m A B C D E F : ℤ) :
    enc1254 k s p (n • e + (a+b)) (total1277 n T R Z U V X Y L W H m A B C D E F)
      (m*(mass1272 n T R*J*expr1238 (n+1) t w (t*u) (w*v) M) +
       charge1275 (R*t) (R*w) (T*u) (T*v) A B C D E F) :=
  plus1254 (scale1264 m (serEq1273 ref hu.1 hv.1 hl hw hh))
    (corrEq1275 ge hu hv hl hw hh A B C D E F)

end Gap

open Finset
namespace Gap

lemma part1279 {l h r : ℝ} (m : r ∈ Set.Icc l h) :
    ∃ a ∈ Set.Icc (0:ℝ) 1, (1-a)*l+a*h=r := by
  obtain ⟨hl,hh⟩ := m
  rcases (hl.trans hh).eq_or_lt with b|b
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  have t := sub_pos.mpr b
  refine ⟨(r-l)/(h-l),⟨div_nonneg (by linarith) t.le,(div_le_one t).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

end Gap

open Finset
namespace Gap

lemma quot1280 {d n : ℕ} (h : d ∣ n) :
    (((n:ℤ)/(d:ℤ):ℤ):ℝ)*(d:ℝ)=n := by
  have t : (d:ℤ) ∣ (n:ℤ) := by exact_mod_cast h
  exact_mod_cast Int.ediv_mul_cancel t

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def prod1285 (T : ℕ) (l : ℤ) : ℕ → ℤ
  | 0 => 1
  | i+1 => prod1285 T l i * (T-i*l)

lemma prodEq1285 (T : ℕ) (l : ℤ) (u : ℝ) (eq : (l:ℝ)=T*u) (i : ℕ) :
    (prod1285 T l i:ℝ) = (T:ℝ)^i*(i.factorial:ℝ)*factor1238 1 u i := by
  have g : (prod1285 T l i:ℝ) = ∏ j ∈ range i, ((T:ℝ)-j*(T*u)) := by
    induction i with
    | zero => simp [prod1285]
    | succ i ih =>
      rw [prod1285,prod_range_succ]
      push_cast
      rw [ih,eq]
  rw [g]
  simp_rw [show ∀ j : ℕ,(T:ℝ)-j*(T*u)=T*(1-j*u) by intro;ring,prod_mul_distrib,
    prod_const,card_range]
  unfold factor1238
  have hf : (0:ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  rw [mul_assoc,mul_div_cancel₀ _ hf.ne']

def vec1285 (k : ℕ) (s : Powers1253) (j : Fin 4) (n T : ℕ) (l h : ℤ) (i : ℕ) :=
  if l=h then lit1255 (prod1285 T l i) else vec1276 k s j n T l h i

def pow1285 (k : ℕ) (s : Powers1253) (j : Fin 4) (n : ℕ) (l h : ℤ) (i : ℕ) :=
  if l=h then lit1255 (l^i) else pow1276 k s j n l h i

def deg1285 (j : Fin 4) (n : ℕ) (l h : ℤ) : Powers1253 :=
  if l=h then 0 else n • unit1263 j

lemma bank1285 (k : ℕ) (s : Powers1253) (p : Point1253) (j : Fin 4) (n T : ℕ)
    (l h : ℤ) (hn : 2 ≤ n) (r : ℝ) (hr : (1-p j)*l+p j*h=(T:ℝ)*r) :
    blocks1275 k s p (deg1285 j n l h) n T (vec1285 k s j n T l h)
      (pow1285 k s j n l h) r := by
  unfold vec1285 pow1285
  by_cases q : l=h
  · subst h
    have e : (l:ℝ)=T*r := by linarith
    simp only [deg1285,if_true]
    constructor
    · intro i _
      rw [← prodEq1285 T l r e]
      exact litEnc1255 _ _ _ _
    intro i _
    rw [← e,← Int.cast_pow]
    exact litEnc1255 _ _ _ _
  · simpa only [deg1285,if_neg q] using bank1276 k s p j n T l h hn r hr

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def deg1286 (n : ℕ) (l h i j : ℤ) := n • unit1263 2 + (deg1285 0 n l h+deg1285 1 n i j)

def direct1286 (k n T R : ℕ) (Z : Table1270) (P l h i j r w m A B C D E F : ℤ) :=
  let s := strides1262 (deg1286 n l h i j)
  total1277 n T R Z (vec1285 k s 0 n T l h) (vec1285 k s 1 n T i j)
    (pow1285 k s 0 n l h) (pow1285 k s 1 n i j)
    (seg1263 k s 2 r w) (seg1263 k s 2 (P-r) (P-w)) (seg1263 k s 2 1 1)
    m A B C D E F

lemma directEq1286 {n T R : ℕ} (ge : 3 ≤ n) {Z : Table1270} {M : Score1181} {J : ℝ}
    {t w u v : ℝ} (ref : ref1270 Z M J)
    (P l h i j r z m A B C D E F : ℤ)
    (hu : (1-p 0)*l+p 0*h=(T:ℝ)*u) (hv : (1-p 1)*i+p 1*j=(T:ℝ)*v)
    (ht : (1-p 2)*r+p 2*z=(R:ℝ)*t) (hw : (R:ℝ)*(t+w)=P) :
    enc1254 k (strides1262 (deg1286 n l h i j)) p (deg1286 n l h i j)
      (direct1286 k n T R Z P l h i j r z m A B C D E F)
      (m*(mass1272 n T R*J*expr1238 (n+1) t w (t*u) (w*v) M) +
       charge1275 (R*t) (R*w) (T*u) (T*v) A B C D E F) := by
  let s := strides1262 (deg1286 n l h i j)
  have a := dir1263 k s p 2 r z
  have b := dir1263 k s p 2 (P-r) (P-z)
  have c := dir1263 k s p 2 1 1
  rw [ht] at a
  push_cast at b c
  rw [show (1-p 2)*(P-r:ℝ)+p 2*(P-z:ℝ)=R*w by linear_combination -ht-hw] at b
  rw [show (1-p 2)*1+p 2*1=1 by ring] at c
  exact totalEq1277 ge ref (bank1285 k s p 0 n T l h (by omega) u hu)
    (bank1285 k s p 1 n T i j (by omega) v hv) a b c m A B C D E F

end Gap

open Finset
namespace Gap

lemma box1287 {k n T R : ℕ} (ge : 3 ≤ n) {Z : Table1270} {M : Score1181} {J : ℝ}
    {t w u v : ℝ} (ref : ref1270 Z M J)
    {P l h i j r z m A B C D E F : ℤ}
    (hu : (T:ℝ)*u ∈ Set.Icc (l:ℝ) h) (hv : (T:ℝ)*v ∈ Set.Icc (i:ℝ) j)
    (ht : (R:ℝ)*t ∈ Set.Icc (r:ℝ) z) (hw : (R:ℝ)*(t+w)=P)
    (ok : accept1276 k (width1262 (deg1286 n l h i j)) (direct1286 k n T R Z P l h i j r z m A B C D E F)) :
    0 ≤ m*(mass1272 n T R*J*expr1238 (n+1) t w (t*u) (w*v) M) +
       charge1275 (R*t) (R*w) (T*u) (T*v) A B C D E F := by
  obtain ⟨a,ma,ea⟩ := part1279 hu
  obtain ⟨b,mb,eb⟩ := part1279 hv
  obtain ⟨c,mc,ec⟩ := part1279 ht
  let p : Point1253 := ![a,b,c,0]
  have hp (x) : p x ∈ Set.Icc (0:ℝ) 1 := by
    fin_cases x
    · exact ma
    · exact mb
    · exact mc
    · exact ⟨le_refl 0,zero_le_one⟩
  exact valid1276 (format1262 _) hp (directEq1286 ge ref P l h i j r z m A B C D E F ea eb ec hw) ok

def shift1287 (q : ℕ) (b : Bool) (Z : Table1270) : ℕ → Table1270
  | 0 => Z
  | n+1 => fun i j => q * shift1287 q b Z n i j + step1270 b (shift1287 q b Z n) i j

lemma shiftEq1287 {Z : Table1270} {M : Score1181} {J : ℝ} (h : ref1270 Z M J)
    (q : ℕ) (p : 0 < q) (b : Bool) (n : ℕ) :
    ref1270 (shift1287 q b Z n) ((act1181 (1/q) (if b then 1 else 0))^[n] M) (q^n*J) := by
  induction n with
  | zero => simpa [shift1287] using h
  | succ n ih =>
    intro i j
    rw [shift1287,Function.iterate_succ_apply',expand1232,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,ih,stepEq1270 ih b]
    have hn : (0:ℝ)<q := by exact_mod_cast p
    rw [pow_succ]
    field_simp

def cap1287 (q : ℕ) (m : Fin 4) (c d : ℕ) :=
  shift1287 q false (shift1287 q true (table1270 m) c) d

lemma capEq1287 (q : ℕ) (p : 0 < q) (m : Fin 4) (c d : ℕ) :
    ref1270 (cap1287 q m c d) (cap1240 (1/q) c d (mat1227 m)) ((q:ℝ)^(c+d)) := by
  rw [pow_add,mul_comm]
  simpa [cap1287,cap1240] using shiftEq1287 (shiftEq1287 (tableEq1270 m) q p true c) q p false d

end Gap

open Finset
namespace Gap

def count1288 (c d : ℕ) : ℤ := 5-c-d

def den1288 (n c d : ℕ) : ℤ := mass1272 n 60 5 * 5^(c+d)

def base1288 (n c d : ℕ) (m : Fin 4) (f g e z N : ℤ) :=
  let D := den1288 n c d
  let r := count1288 c d
  450000*D*N - 450000*(D/39916800)*norm1207 m*143 -
    90000*(5^(c+d)*60^n)*100*norm1207 m*(4*r)^(n+1) -
    3600*D*((5*c-(c+d:ℤ))*(5*f+g)+5*(z*(c+d:ℤ)-e*c*c))-1

def sum1288 (k n c d : ℕ) (m : Fin 4) (f g e z N l h i j r w : ℤ) :=
  let D := den1288 n c d
  direct1286 k n 60 5 (cap1287 5 m c d) (count1288 c d) l h i j r w (-450000)
    (base1288 n c d m f g e z N) (-18000*(5*f-2*e*c)*D)
    (-300*(g-f+z)*D) (300*(f-z)*D) (D*g) (18000*D*e)

def pass1288 (k n c d : ℕ) (m : Fin 4) (f g e z N l h i j r w : ℤ) :=
  accept1276 k (width1262 (deg1286 n l h i j)) (sum1288 k n c d m f g e z N l h i j r w)

lemma denEq1288 (n c d : ℕ) :
    (den1288 n c d:ℝ)=mass1272 n 60 5*(5:ℝ)^(c+d) := by
  simp [den1288]

lemma quot1288 (n c d : ℕ) (ge : 10 ≤ n) :
    (((den1288 n c d)/39916800:ℤ):ℝ)*39916800=(den1288 n c d:ℝ) := by
  have a : (39916800:ℕ) ∣ mass1272 n 60 5 :=
    (show 39916800=Nat.factorial 11 by decide) ▸
    (Nat.factorial_dvd_factorial (show 11 ≤ n+1 by omega)).trans (dvd_mul_right _ _)
  have b : (39916800:ℤ) ∣ den1288 n c d := dvd_mul_of_dvd_left (by exact_mod_cast a) _
  exact_mod_cast Int.ediv_mul_cancel b

end Gap

open Finset
namespace Gap

def low1290 (i : ℕ) : ℤ := if i=0 then 0 else if i=5 then 3 else 60/(i:ℤ)
def hi1290 (i : ℕ) : ℤ := if i=0 ∨ i=5 then 12 else 60/(i:ℤ)
def left1290 (i : ℕ) := if i=0 then 5 else i
def start1290 (c d j : ℕ) : ℤ := max 0 (count1288 c d-left1290 j)
def stop1290 (c d i : ℕ) : ℤ := min (count1288 c d) (left1290 i)
def up1290 (j : ℕ) : ℤ := if j=0 then 3 else hi1290 j
def order1290 (m : Fin 4) (b : ℕ) :=
  if b=0 then (if m=0 then 22 else 20) else if b=1 then 18 else
  if b=2 then (if m=0 then 15 else 14) else if b=3 then (if m=0 then 13 else 12) else 10

def row1290 (m : Fin 4) (f g e z N : ℤ) (c d : ℕ) :=
  ∀ a : Fin 5, ∀ b : Fin 6, start1290 c d b ≤ stop1290 c d a →
    pass1288 419 (order1290 m (c+d)) c d m f g e z N
      (low1290 a) (hi1290 a) (low1290 b) (up1290 b) (start1290 c d b) (stop1290 c d a)

lemma orderEq1290 (m : Fin 4) (b : ℕ) : 10 ≤ order1290 m b := by
  unfold order1290
  split_ifs <;> decide
end Gap

open Finset
namespace Gap

lemma rate1292 (n c d : ℕ) (r A : ℝ) :
    450000*(den1288 n c d:ℝ)*rem1235 (n+1) r A =
    90000*(5^(c+d)*60^n)*A*(4*(5*r))^(n+1) := by
  rw [denEq1288]
  unfold mass1272 rem1235
  push_cast
  have hp : (0:ℝ)<(n+1).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp
  rw [show (300:ℝ)=60*5 by norm_num]
  simp only [mul_pow,pow_succ]
  ring

lemma fee1292 (n c d : ℕ) (ge : 10 ≤ n) (m : Fin 4) :
    450000*(den1288 n c d:ℝ)*err1227 m =
    450000*(((den1288 n c d)/39916800:ℤ):ℝ)*norm1207 m*143 := by
  unfold err1227 fee1204
  linear_combination -(450000*(norm1207 m:ℝ)*143/39916800)*quot1288 n c d ge

noncomputable def fixed1292 (c d f g e z : ℝ) :=
  c*tax1226 f g (1/5) 1 + d*tax1226 f g (1/5) 0 +
    z*((c+d)*(1/5)^2) - e*(c*(1/5))^2

lemma fixedEq1292 (c d f g e z : ℝ) :
    125*fixed1292 c d f g e z =
    (5*c-(c+d))*(5*f+g)+5*(z*(c+d)-e*c*c) := by
  unfold fixed1292 tax1226
  ring

end Gap

open Finset
namespace Gap

lemma baseEq1293 (n c d : ℕ) (ge : 10 ≤ n) (m : Fin 4) (f g e z N : ℤ)
    (r : ℝ) (hr : 5*r=count1288 c d) :
    (base1288 n c d m f g e z N:ℝ) =
    -450000*(den1288 n c d:ℝ)*(rem1235 (n+1) r (100*(norm1207 m:ℝ))+
      (err1227 m-N)+fixed1292 c d f g e z)-1 := by
  have a := rate1292 n c d r (100*(norm1207 m:ℝ))
  rw [hr] at a
  unfold base1288
  dsimp only
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_one,Int.cast_ofNat,
    Int.cast_natCast]
  linear_combination a + fee1292 n c d ge m +
    3600*(den1288 n c d:ℝ)*fixedEq1292 c d f g e z

lemma tax1293 (c d t w u v f g e z A D B : ℝ)
    (r : A = -450000*D*(B+fixed1292 c d f g e z)-1) :
    cubic1274 (5*t) (5*w) A (-18000*(5*f-2*e*c)*D)
      (-300*(g-f+z)*D*(60*u)+18000*D*e) (300*(f-z)*D*(60*v))
      (D*g*(60*u)^2) (D*g*(60*v)^2) =
    -450000*D*(B+(c*tax1226 f g (1/5) 1+d*tax1226 f g (1/5) 0+
      t*(1-t*u)*(f+g*(t*u))+w*(0-w*v)*(f+g*(w*v)))+
      z*((c+d)*(1/5)^2+t*(t*u)+w*(w*v))-e*(c*(1/5)+t)^2)-1 := by
  rw [r]
  unfold cubic1274 fixed1292 tax1226
  ring

end Gap

open Finset
namespace Gap

def target1295 (n c d : ℕ) (m : Fin 4) (f g e z N : ℤ) (t w u v : ℝ) :=
  expr1238 (n+1) t w (t*u) (w*v) (cap1240 (1/5) c d (mat1227 m)) +
    rem1235 (n+1) (t+w) (100*(norm1207 m:ℝ))+(err1227 m-N) +
    (c*tax1226 f g (1/5) 1+d*tax1226 f g (1/5) 0+
      t*(1-t*u)*(f+g*(t*u))+w*(0-w*v)*(f+g*(w*v)))+
    z*((c+d:ℝ)*(1/5)^2+t*(t*u)+w*(w*v))-e*(c*(1/5:ℝ)+t)^2 < 0

lemma inside1295 {k n c d : ℕ} (ge : 10 ≤ n) {m : Fin 4} {f g e z N l h i j r y : ℤ}
    (ok : pass1288 k n c d m f g e z N l h i j r y)
    {t w u v : ℝ} (ht : 5*t ∈ Set.Icc (r:ℝ) y) (hw : 5*(t+w)=count1288 c d)
    (hu : 60*u ∈ Set.Icc (l:ℝ) h) (hv : 60*v ∈ Set.Icc (i:ℝ) j) :
    target1295 n c d m f g e z N t w u v := by
  unfold pass1288 sum1288 at ok
  have b := box1287 (by omega : 3 ≤ n) (capEq1287 5 (by decide) m c d)
    (u:=u) (v:=v) (t:=t) (w:=w) (by simpa using hu) (by simpa using hv)
    (by simpa using ht) (by simpa using hw) ok
  unfold charge1275 at b
  simp only [Int.cast_neg,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Nat.cast_ofNat,
    Int.cast_natCast] at b
  have eq := tax1293 c d t w u v f g e z _ _ _ (baseEq1293 n c d ge m f g e z N (t+w) hw)
  rw [eq,← denEq1288] at b
  have hn : (0:ℝ) ≤ den1288 n c d := by rw [denEq1288];positivity
  unfold target1295
  by_contra! h
  linarith only [b,mul_nonneg hn h]

end Gap

open Finset
namespace Gap

lemma pick1296 {t x : ℝ} (a : axis1239 (1/5) t x) (le : t ≤ 1) :
    ∃ r : ℝ, x=t*r ∧ ∃ i : Fin 5, 5*t ≤ left1290 i ∧
      60*r ∈ Set.Icc (low1290 i:ℝ) (hi1290 i) := by
  obtain ⟨r,e,h,v⟩ := axis1265 a 5 (by decide)
  refine ⟨r,e,?_⟩
  rcases v with v|⟨i,hi,lt,g⟩
  · obtain ⟨l,u⟩ := v
    refine ⟨0,?_⟩
    norm_num [Set.mem_Icc,low1290,hi1290,left1290] at *
    exact ⟨by linarith,by linarith,by linarith⟩
  have b := a.1.2
  rw [e,g] at b
  refine ⟨⟨i,lt⟩,?_⟩
  have cases : i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;>
    norm_num [g,Set.mem_Icc,low1290,hi1290,left1290] at b ⊢ <;> linarith

lemma split1296 {v w : ℝ} (j : Fin 5) (b : 5*w ≤ left1290 j)
    (a : 60*v ∈ Set.Icc (low1290 j:ℝ) (hi1290 j)) :
    ∃ i : Fin 6, 5*w ≤ left1290 i ∧ 60*v ∈ Set.Icc (low1290 i:ℝ) (up1290 i) := by
  by_cases z : j.val=0
  · rw [z] at b a
    norm_num [Set.mem_Icc,low1290,hi1290,left1290] at a b
    rcases le_total (60*v) 3 with h|h
    · refine ⟨0,?_⟩
      norm_num [Set.mem_Icc,low1290,up1290,left1290]
      exact ⟨b,a.1,h⟩
    · refine ⟨5,?_⟩
      norm_num [Set.mem_Icc,low1290,up1290,left1290,hi1290]
      exact ⟨b,h,a.2⟩
  refine ⟨⟨j.val,by omega⟩,b,?_⟩
  simpa only [up1290,if_neg z]

end Gap

open Finset
namespace Gap

lemma rowEq1297 {m : Fin 4} {f g e z N : ℤ} {c d : ℕ} (a : row1290 m f g e z N c d) :
    major1240 (1/5) 1 (mat1227 m) (err1227 m-N) f g e z (100*(norm1207 m:ℝ))
      c d (order1290 m (c+d)+1) := by
  intro t w x y b h s
  have ht := (axis1265 b 1 (by decide)).choose_spec.2.1
  have hw := (axis1265 h 1 (by decide)).choose_spec.2.1
  have pos : 0 ≤ (c+d:ℝ)*(1/5) := by positivity
  obtain ⟨u,rfl,i,lt,hu⟩ := pick1296 b (by linarith)
  obtain ⟨v,rfl,j,lw,hv⟩ := pick1296 h (by linarith)
  obtain ⟨j,lw,hv⟩ := split1296 j lw hv
  have eq : 5*(t+w)=count1288 c d := by
    unfold count1288
    push_cast
    linarith
  have box : 5*t ∈ Set.Icc (start1290 c d j:ℝ) (stop1290 c d i) := by
    simp only [Set.mem_Icc,start1290,stop1290,Int.cast_max,Int.cast_min,Int.cast_zero,
      Int.cast_sub,Int.cast_natCast,max_le_iff,le_min_iff]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,lt⟩
  have valid : start1290 c d j ≤ stop1290 c d i := by exact_mod_cast box.1.trans box.2
  exact inside1295 (orderEq1290 _ _) (a i j valid) box eq hu hv

lemma allLow1297 {m : Fin 4} {f g e z N : ℤ}
    (a : ∀ c d : ℕ, c+d ≤ 5 → row1290 m f g e z N c d) : plain1243 m f g e z N := by
  intro c d h _
  exact ⟨_,rowEq1297 (a c d h)⟩

end Gap

open Finset
namespace Gap

end Gap

open Finset
namespace Gap

def act1302 (x : ℤ) (b : Bool) (Z : Table1270) : Table1270 :=
  fun i j => 100*Z i j+x*step1270 b Z i j

def rep1302 (x : ℤ) (b : Bool) (Z : Table1270) : ℕ → Table1270
  | 0 => Z
  | n+1 => act1302 x b (rep1302 x b Z n)

def board1302 (m : Fin 4) (P : ℤ) (c d : ℕ) (b : ℤ) (a : Bool) :=
  rep1302 P false (rep1302 P true (act1302 b a (table1270 m)) c) d

def degree1302 (n : ℕ) (l h i j : ℤ) :=
  unit1263 3 + (n • (unit1263 2+unit1263 3) + (deg1285 0 n l h + deg1285 1 n i j))

def left1302 (P : ℤ) (c d : ℕ) (b : ℤ) := 100-b-(c+d:ℤ)*P

-- Both arguments on a diagonal carry the same factor X. Multiply it
-- in once per diagonal to keep the intermediate integers smaller.
lemma row_factor (T W X : Code1254) (f : ℕ → ℕ → Code1254) (n i : ℕ) :
    row1269 (T*X) (W*X) f n i = X^n * row1269 T W f n i := by
  induction n generalizing i with
  | zero => simp [row1269]
  | succ n ih =>
    rw [row1269, row1269, ih, mul_pow, pow_succ X]
    ring

def factoredTriangle (T W X H : Code1254) (f : ℕ → ℕ → Code1254) : ℕ → Code1254
  | 0 => f 0 0
  | n+1 => H * factoredTriangle T W X H f n + X^(n+1) * row1269 T W f (n+1) 0

lemma triangle_eq (T W X H : Code1254) (f : ℕ → ℕ → Code1254) (n : ℕ) :
    factoredTriangle T W X H f n = tri1269 (T*X) (W*X) H f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [factoredTriangle, tri1269, ih, row_factor]

def factoredTotal (n T R : ℕ) (Z : Table1270) (U V X Y : ℕ → Code1254)
    (L W q H : Code1254) (m A B C D E F : ℤ) :=
  lit1255 m * factoredTriangle L W q H
    (fun i j => lit1255 ((factor1272 n T R i j:ℤ)*diff1270 Z i j) * (U i * V j)) n +
    corr1275 n (L*q) (W*q) H X Y A B C D E F

lemma total_factor (n T R : ℕ) (Z : Table1270) (U V X Y : ℕ → Code1254)
    (L W q H : Code1254) (m A B C D E F : ℤ) :
    factoredTotal n T R Z U V X Y L W q H m A B C D E F =
      total1277 n T R Z U V X Y (L*q) (W*q) H m A B C D E F := by
  unfold factoredTotal total1277 ser1273
  rw [triangle_eq]

def value1302 (k n T W : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (L H l h i j r w F G E J b : ℤ) :=
  let s := strides1262 (degree1302 n l h i j)
  let R := 100*W
  let D : ℤ := mass1272 n T R * 100^(c+d+1)
  let Q : ℤ := 1000000*(T:ℤ)^2*(R:ℤ)^3
  let q := left1302 P c d L
  let x := seg1263 k s 3 q (left1302 P c d H)
  let y := seg1263 k s 3 1 1
  let pay := ((if a then 100 else 0)-b)*E
  let b0 := -1 - Q*(D/39916800)*143*norm1207 m -
    Q*100^(c+d+1)*((T:ℤ)*W)^n*(4*q)^(n+1)*3*norm1207 m -
    D*(T:ℤ)^2*(R:ℤ)^3*(10000*pay+25*max 0 J*(H-L)^2+
      (100*c-(c+d:ℤ)*P)*(100*F*P+G*P^2))
  factoredTotal n T R (board1302 m P c d b a)
    (vec1285 k s 0 n T l h) (vec1285 k s 1 n T i j)
    (pow1285 k s 0 n l h) (pow1285 k s 1 n i j)
    (seg1263 k s 2 r w) (seg1263 k s 2 (W-r) (W-w)) x (seg1263 k s 2 1 1*y)
    (-Q) b0 (-1000000*D*T^2*R^2*F)
    (-1000000*D*T*R*(G-F)) (1000000*D*T*R*F) (1000000*D*G) 0

def test1302 (k n T W : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (L H l h i j r w F G E U V J : ℤ) :=
  let s := strides1262 (degree1302 n l h i j)
  let atb := fun b => value1302 k n T W m P c d a L H l h i j r w
    (F+U*b) (G+V*b) (E+J*b) (100*J) b
  accept1276 k (width1262 (degree1302 n l h i j))
    (seg1263 k s 3 1 0 * atb L + seg1263 k s 3 0 1 * atb H)

end Gap

open Finset
namespace Gap

noncomputable def head1304 (m : Fin 4) (P : ℤ) (c d : ℕ) (b : ℝ) (a : Bool) :=
  cap1240 (P/100) c d (act1181 (b/100) (if a then 1 else 0) (mat1227 m))

lemma actEq1304 {Z : Table1270} {M : Score1181} {J : ℝ} (h : ref1270 Z M J) (x : ℤ) (a : Bool) :
    ref1270 (act1302 x a Z) (act1181 (x/100) (if a then 1 else 0) M) (100*J) := by
  intro i j
  unfold act1302
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,h,stepEq1270 h a,expand1232]
  push_cast
  ring

lemma repEq1304 {Z : Table1270} {M : Score1181} {J : ℝ} (h : ref1270 Z M J)
    (x : ℤ) (a : Bool) (n : ℕ) :
    ref1270 (rep1302 x a Z n) ((act1181 (x/100) (if a then 1 else 0))^[n] M) (100^n*J) := by
  induction n with
  | zero => simpa [rep1302] using h
  | succ n ih =>
    rw [rep1302,Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact actEq1304 ih x a

lemma boardEq1304 (m : Fin 4) (P : ℤ) (c d : ℕ) (b : ℤ) (a : Bool) :
    ref1270 (board1302 m P c d b a) (head1304 m P c d b a) (100^(c+d+1)) := by
  rw [pow_succ,pow_add,mul_comm (100^c:ℝ),mul_assoc]
  simpa [board1302,head1304,cap1240] using
    repEq1304 (repEq1304 (actEq1304 (tableEq1270 m) b a) P true c) P false d

end Gap

open Finset
namespace Gap

noncomputable def mix1305 (r : ℝ) (M N : Score1181) : Score1181 :=
  fun i j => blend1184 (M i j) (N i j) r

lemma iter1305 (r : ℝ) (M N : Score1181) (f : Score1181 → Score1181)
    (h : ∀ A B, f (mix1305 r A B)=mix1305 r (f A) (f B)) (i : ℕ) :
    f^[i] (mix1305 r M N)=mix1305 r (f^[i] M) (f^[i] N) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply',ih,h]

lemma headEq1305 (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool) (L H r : ℝ) :
    head1304 m P c d (blend1184 L H r) a =
    mix1305 r (head1304 m P c d L a) (head1304 m P c d H a) := by
  have b (x y : ℝ) (M N : Score1181) (n : ℕ) :
      (act1181 x y)^[n] (mix1305 r M N)=mix1305 r ((act1181 x y)^[n] M) ((act1181 x y)^[n] N) := by
    apply iter1305
    intro A B
    funext i j
    unfold act1181 mix1305 blend1184
    ring
  have h (x : ℝ) (M : Score1181) : act1181 (blend1184 L H r/100) x M =
      mix1305 r (act1181 (L/100) x M) (act1181 (H/100) x M) := by
    funext i j
    unfold mix1305 act1181 blend1184
    ring
  unfold head1304 cap1240
  rw [h,b,b]

lemma exprEq1305 (k : ℕ) (t w x y r : ℝ) (M N : Score1181) :
    expr1238 k t w x y (mix1305 r M N) =
    blend1184 (expr1238 k t w x y M) (expr1238 k t w x y N) r := by
  have h (a : ℝ) (A B : Score1181) (i : ℕ) :
      (delta1232 a)^[i] (mix1305 r A B) =
      mix1305 r ((delta1232 a)^[i] A) ((delta1232 a)^[i] B) := by
    apply iter1305
    intro F G
    funext u v
    unfold delta1232 mix1305 blend1184
    ring
  have b (a u v : ℝ) : a*blend1184 u v r=blend1184 (a*u) (a*v) r := by
    unfold blend1184
    ring
  unfold expr1238
  simp only [h,mix1305,b,blendSum1184]

end Gap

open Finset
namespace Gap

def denominator1306 (n T W c d : ℕ) : ℤ :=
  mass1272 n T (100*W)*100^(c+d+1)

lemma denomEq1306 (n T W c d : ℕ) :
    (denominator1306 n T W c d:ℝ)=mass1272 n T (100*W)*(100:ℝ)^(c+d+1) := by
  simp [denominator1306]

lemma err1306 (n T W c d : ℕ) (ge : 10 ≤ n) (m : Fin 4) :
    (((denominator1306 n T W c d)/39916800:ℤ):ℝ)*143*norm1207 m =
      (denominator1306 n T W c d:ℝ)*err1227 m := by
  have a : (39916800:ℕ) ∣ mass1272 n T (100*W) :=
    (show 39916800=Nat.factorial 11 by decide) ▸
    (Nat.factorial_dvd_factorial (show 11 ≤ n+1 by omega)).trans (dvd_mul_right _ _)
  have b : (39916800:ℤ) ∣ denominator1306 n T W c d := dvd_mul_of_dvd_left (by exact_mod_cast a) _
  have g : (((denominator1306 n T W c d)/39916800:ℤ):ℝ)*39916800 =
      (denominator1306 n T W c d:ℝ) := by exact_mod_cast Int.ediv_mul_cancel b
  unfold err1227 fee1204
  linear_combination (norm1207 m:ℝ)*143/39916800*g

lemma tail1306 (n T W c d : ℕ) (q A : ℝ) :
    100^(c+d+1)*((T:ℝ)*W)^n*(4*q)^(n+1)*3*A =
    (denominator1306 n T W c d:ℝ)*rem1235 (n+1) (q/100) (3*(100*A)) := by
  rw [denomEq1306]
  unfold mass1272 rem1235
  push_cast
  have h : (0:ℝ)<(n+1).factorial := by exact_mod_cast Nat.factorial_pos _
  simp only [mul_pow,div_pow,pow_succ]
  field_simp

end Gap

open Finset
namespace Gap

noncomputable def bill1307 (c d P a b F G E J L H t w u v : ℝ) :=
  (a-b/100)*E + max 0 J*(H-L)^2/40000 +
  (c*tax1226 F G (P/100) 1+d*tax1226 F G (P/100) 0+
  t*(1-t*u)*(F+G*(t*u))+w*(0-w*v)*(F+G*(w*v)))

def scale1307 (T R : ℝ) := 1000000*T^2*R^3

set_option maxHeartbeats 1500000 in
lemma charge1307 (D T R err rem c d P a b F G E J L H t w u v : ℝ) :
    let Q := scale1307 T R
    let pay := (100*a-b)*E
    let A := -1-Q*(D*err)-Q*(D*rem)-
      D*T^2*R^3*(10000*pay+25*max 0 J*(H-L)^2+(100*c-(c+d)*P)*(100*F*P+G*P^2))
    cubic1274 (R*t) (R*w) A (-1000000*D*T^2*R^2*F)
      (-1000000*D*T*R*(G-F)*(T*u)+0)
      (1000000*D*T*R*F*(T*v)) (1000000*D*G*(T*u)^2) (1000000*D*G*(T*v)^2) =
    -1-Q*D*(err+rem+bill1307 c d P a b F G E J L H t w u v) := by
  dsimp only
  unfold cubic1274 bill1307 tax1226 scale1307
  ring

noncomputable def endpoint1307 (n : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (L H F G E J b t w u v : ℝ) :=
  expr1238 (n+1) t w (t*u) (w*v) (head1304 m P c d b a) +
  (err1227 m + rem1235 (n+1) ((100-L-(c+d:ℝ)*P)/100) (3*(100*(norm1207 m:ℝ))) +
    bill1307 c d P (if a then 1 else 0) b F G E J L H t w u v)

lemma truth1307 (a : Bool) : ((if a then 100 else 0:ℤ):ℝ)=100*(if a then 1 else 0:ℝ) := by
  cases a <;> norm_num

end Gap

open Finset
namespace Gap

def initial1308 (n T W : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (L H F G E J b : ℤ) :=
  let R := 100*W
  let D := denominator1306 n T W c d
  let Q : ℤ := 1000000*(T:ℤ)^2*(R:ℤ)^3
  let q := left1302 P c d L
  let pay := ((if a then 100 else 0)-b)*E
  (-1 - Q*(D/39916800)*143*norm1207 m -
    Q*100^(c+d+1)*((T:ℤ)*W)^n*(4*q)^(n+1)*3*norm1207 m -
    D*(T:ℤ)^2*(R:ℤ)^3*(10000*pay+25*max 0 J*(H-L)^2+
      (100*c-(c+d:ℤ)*P)*(100*F*P+G*P^2)))

set_option maxHeartbeats 800000 in
lemma initialEq1308 (n T W : ℕ) (ge : 10 ≤ n) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (L H F G E J b : ℤ) :
    let R : ℝ := 100*W
    let D : ℝ := denominator1306 n T W c d
    let Q := scale1307 T R
    let pay := (100*(if a then 1 else 0:ℝ)-b)*E
    let rem := rem1235 (n+1) ((100-L-(c+d:ℝ)*P)/100) (3*(100*(norm1207 m:ℝ)))
    (initial1308 n T W m P c d a L H F G E J b:ℝ) =
    -1-Q*(D*err1227 m)-Q*(D*rem)-
      D*T^2*R^3*(10000*pay+25*max 0 (J:ℝ)*(H-L:ℝ)^2+
      (100*c-(c+d:ℝ)*P)*(100*F*P+G*(P:ℝ)^2)) := by
  dsimp only
  unfold initial1308 scale1307 left1302
  dsimp only
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_one,Int.cast_ofNat,
    Int.cast_pow,Int.cast_natCast,Int.cast_max,Int.cast_zero,Nat.cast_mul,Nat.cast_ofNat,truth1307]
  rw [← err1306 n T W c d ge m,← tail1306]
  ring

end Gap

open Finset
namespace Gap

noncomputable def fee1309 (n T W c d : ℕ) :=
  scale1307 T (100*W)*(denominator1306 n T W c d:ℝ)

set_option maxHeartbeats 800000 in
lemma chargeEq1309 (n T W : ℕ) (ge : 10 ≤ n) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (L H F G E J b : ℤ) (t w u v : ℝ) :
    let R := 100*W
    let D := denominator1306 n T W c d
    let Q : ℤ := 1000000*(T:ℤ)^2*(R:ℤ)^3
    ((-Q:ℤ):ℝ)*(mass1272 n T R*100^(c+d+1)*
      expr1238 (n+1) t w (t*u) (w*v) (head1304 m P c d b a)) +
    charge1275 (R*t) (R*w) (T*u) (T*v) (initial1308 n T W m P c d a L H F G E J b)
      (-1000000*D*T^2*R^2*F) (-1000000*D*T*R*(G-F)) (1000000*D*T*R*F) (1000000*D*G) 0 =
    -1-fee1309 n T W c d*endpoint1307 n m P c d a L H F G E J b t w u v := by
  dsimp only
  unfold charge1275 fee1309 endpoint1307
  rw [← denomEq1306]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast,
    Int.cast_zero,Nat.cast_mul,Nat.cast_ofNat]
  rw [initialEq1308 n T W ge]
  rw [charge1307]
  unfold scale1307
  ring

end Gap

open Finset
namespace Gap

def side1310 (n : ℕ) (l h i j : ℤ) :=
  n • (unit1263 2+unit1263 3) + (deg1285 0 n l h + deg1285 1 n i j)

set_option maxHeartbeats 800000 in
lemma eval1310 {n T W : ℕ} (ge : 10 ≤ n) (k : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ)
    (a : Bool) (L H l h i j r z F G E J b : ℤ)
    (p : Point1253) (t w u v : ℝ)
    (hu : blend1184 l h (p 0)=T*u) (hv : blend1184 i j (p 1)=T*v)
    (ht : blend1184 r z (p 2)*(t+w)=W*t)
    (hq : blend1184 (left1302 P c d L) (left1302 P c d H) (p 3)=100*(t+w)) :
    enc1254 k (strides1262 (degree1302 n l h i j)) p (side1310 n l h i j)
      (value1302 k n T W m P c d a L H l h i j r z F G E J b)
      (-1-fee1309 n T W c d*endpoint1307 n m P c d a L H F G E J b t w u v) := by
  let s := strides1262 (degree1302 n l h i j)
  let A := bank1285 k s p 0 n T l h (by omega) u hu
  let B := bank1285 k s p 1 n T i j (by omega) v hv
  have x := dir1263 k s p 3 (left1302 P c d L) (left1302 P c d H)
  unfold blend1184 at ht hq
  rw [hq] at x
  have hl := times1255 (dir1263 k s p 2 r z) x
  have hw := times1255 (dir1263 k s p 2 (W-r) (W-z)) x
  have hh := times1255 (dir1263 k s p 2 1 1) (dir1263 k s p 3 1 1)
  simp only [Int.cast_one,mul_one,sub_add_cancel] at hh
  push_cast at hw
  rw [show ((1-p 2)*r+p 2*z)*(100*(t+w))=(((100*W:ℕ):ℝ)*t) by
    push_cast;linear_combination 100*ht] at hl
  rw [show ((1-p 2)*(W-r:ℝ)+p 2*(W-z:ℝ))*(100*(t+w))=(((100*W:ℕ):ℝ)*w) by
    push_cast;linear_combination -100*ht] at hw
  rw [← chargeEq1309 n T W ge]
  simp only [value1302, total_factor]
  exact totalEq1277 (by omega : 3 ≤ n) (boardEq1304 m P c d b a) A B hl hw hh _ _ _ _ _ _ _

end Gap

open Finset
namespace Gap

noncomputable def ends1311 (n : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (L H F G E U V J b : ℤ) (t w u v : ℝ) :=
  endpoint1307 n m P c d a L H (F+U*b:ℤ) (G+V*b:ℤ) (E+J*b:ℤ) (100*J:ℤ) b t w u v

lemma neg1311 {k n : ℕ} {s d : Powers1253} {p : Point1253} {a b : Code1254} {x y C : ℝ}
    (fmt : format1253 s (unit1263 3+d) n) (hp : ∀ i,p i ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ C)
    (l : enc1254 k s p d a (-1-C*x)) (r : enc1254 k s p d b (-1-C*y))
    (ok : accept1276 k n (seg1263 k s 3 1 0*a + seg1263 k s 3 0 1*b)) :
    blend1184 x y (p 3) < 0 := by
  have t := valid1276 fmt hp (plus1254 (times1255 (dir1263 k s p 3 1 0) l)
    (times1255 (dir1263 k s p 3 0 1) r)) ok
  push_cast at t
  by_contra! h
  unfold blend1184 at h
  linarith only [t,mul_nonneg hc h]

lemma both1311 {n k T W : ℕ} (ge : 10 ≤ n) {m : Fin 4} {P : ℤ} {c d : ℕ}
    {a : Bool} {L H l h i j r z F G E U V J : ℤ}
    (ok : test1302 k n T W m P c d a L H l h i j r z F G E U V J)
    (p : Point1253) (hp : ∀ i,p i ∈ Set.Icc (0:ℝ) 1) (t w u v : ℝ)
    (hu : blend1184 l h (p 0)=T*u) (hv : blend1184 i j (p 1)=T*v)
    (ht : blend1184 r z (p 2)*(t+w)=W*t)
    (hq : blend1184 (left1302 P c d L) (left1302 P c d H) (p 3)=100*(t+w)) :
    blend1184 (ends1311 n m P c d a L H F G E U V J L t w u v)
      (ends1311 n m P c d a L H F G E U V J H t w u v) (p 3) < 0 := by
  have hc : 0 ≤ fee1309 n T W c d := by
    unfold fee1309 scale1307
    rw [denomEq1306]
    positivity
  have q (b : ℤ) := eval1310 ge k m P c d a L H l h i j r z (F+U*b) (G+V*b)
    (E+J*b) (100*J) b p t w u v hu hv ht hq
  exact neg1311 (format1262 _) hp hc (q L) (q H) ok

end Gap

open Finset
namespace Gap

lemma chord1312 (p L H J : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ (max 0 (100*J)/40000-J/100*p*(1-p))*(H-L)^2 := by
  refine mul_nonneg ?_ (sq_nonneg _)
  have f : J*(p*(1-p)) ≤ max 0 (100*J)/100*(1/4) :=
    mul_le_mul (by linarith [le_max_right (0:ℝ) (100*J)])
      (by nlinarith [sq_nonneg (p-1/2)]) (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
      (div_nonneg (le_max_left _ _) (by norm_num))
  linarith

noncomputable def actual1312 (c d P a b F G E J t w u v : ℝ) :=
  (a-b/100)*(E+J*b) + (c*tax1226 F G (P/100) 1+d*tax1226 F G (P/100) 0+
  t*(1-t*u)*(F+G*(t*u))+w*(0-w*v)*(F+G*(w*v)))

set_option maxHeartbeats 1500000 in
lemma bill1312 (p c d P a L H F G E U V J t w u v : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    let b := blend1184 L H p
    actual1312 c d P a b (F+U*b) (G+V*b) E J t w u v ≤
    blend1184 (bill1307 c d P a L (F+U*L) (G+V*L) (E+J*L) (100*J) L H t w u v)
      (bill1307 c d P a H (F+U*H) (G+V*H) (E+J*H) (100*J) L H t w u v) p := by
  dsimp only
  unfold actual1312 bill1307 tax1226 blend1184
  linear_combination chord1312 p L H J hp

lemma remainder1312 (n : ℕ) (r w A : ℝ) (h : 0 ≤ r) (u : r ≤ w) (a : 0 ≤ A) :
    rem1235 n r A ≤ rem1235 n w A := by
  unfold rem1235
  gcongr

end Gap

open Finset
namespace Gap

noncomputable def target1313 (n : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (F G E U V J : ℤ) (b t w u v : ℝ) :=
  expr1238 (n+1) t w (t*u) (w*v) (head1304 m P c d b a) +
    rem1235 (n+1) (t+w) (3*(100*(norm1207 m:ℝ))) + err1227 m +
    actual1312 c d P (if a then 1 else 0) b (F+U*b) (G+V*b) E J t w u v

set_option maxHeartbeats 1000000 in
lemma below1313 (n : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool) (L H F G E U V J : ℤ)
    (p t w u v : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (pos : 0 ≤ t+w)
    (high : t+w ≤ (100-L-(c+d:ℝ)*P)/100) :
    target1313 n m P c d a F G E U V J (blend1184 L H p) t w u v ≤
    blend1184 (ends1311 n m P c d a L H F G E U V J L t w u v)
      (ends1311 n m P c d a L H F G E U V J H t w u v) p := by
  have b := bill1312 p c d P (if a then 1 else 0) L H F G E U V J t w u v hp
  dsimp only at b
  have hn := (bounds1207 m).1
  have r := remainder1312 (n+1) _ _ (3*(100*(norm1207 m:ℝ))) pos high (by positivity)
  unfold target1313 ends1311 endpoint1307
  rw [headEq1305,exprEq1305]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  unfold blend1184 at b ⊢
  linarith only [b,r]

end Gap

open Finset
namespace Gap

lemma local1314 {n k T W : ℕ} (ge : 10 ≤ n) {m : Fin 4} {P : ℤ} {c d : ℕ}
    {a : Bool} {L H l h i j r z F G E U V J : ℤ}
    (ok : test1302 k n T W m P c d a L H l h i j r z F G E U V J)
    {b t w u v q : ℝ} (hb : b ∈ Set.Icc (L:ℝ) H)
    (hu : T*u ∈ Set.Icc (l:ℝ) h) (hv : T*v ∈ Set.Icc (i:ℝ) j)
    (ht : W*q ∈ Set.Icc (r:ℝ) z) (eq : q*(t+w)=t)
    (pos : 0 ≤ t+w) (sum : 100*(t+w)=100-b-(c+d:ℝ)*P) :
    target1313 n m P c d a F G E U V J b t w u v < 0 := by
  obtain ⟨x,mx,ex⟩ := part1279 hu
  obtain ⟨y,my,ey⟩ := part1279 hv
  obtain ⟨g,mg,eg⟩ := part1279 ht
  obtain ⟨s,ms,es⟩ := part1279 hb
  let p : Point1253 := ![x,y,g,s]
  have hp (i) : p i ∈ Set.Icc (0:ℝ) 1 := by
    fin_cases i
    · exact mx
    · exact my
    · exact mg
    · exact ms
  have high : t+w ≤ (100-L-(c+d:ℝ)*P)/100 := by linarith [hb.1]
  have hq : blend1184 (left1302 P c d L) (left1302 P c d H) (p 3) = 100*(t+w) := by
    change blend1184 _ _ s = _
    unfold left1302 blend1184
    push_cast
    linarith
  have th : blend1184 r z (p 2)*(t+w)=W*t := by
    change ((1-g)*r+g*z)*(t+w)=_
    rw [eg,mul_assoc,eq]
  have hh := both1311 ge ok p hp t w u v ex ey th hq
  rw [← es]
  exact (below1313 n m P c d a L H F G E U V J s t w u v ms pos high).trans_lt hh

end Gap

open Finset
namespace Gap

lemma share1315 {t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w) :
    ∃ q ∈ Set.Icc (0:ℝ) 1,q*(t+w)=t := by
  by_cases h : t+w=0
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  have p : 0 < t+w := lt_of_le_of_ne (by linarith) (Ne.symm h)
  exact ⟨t/(t+w), ⟨div_nonneg ht p.le,(div_le_one p).mpr (by linarith)⟩, div_mul_cancel₀ _ h⟩

end Gap

open Finset
namespace Gap

def low1316 (i : ℕ) : ℤ := if i=0 then 0 else 6/(i:ℤ)
def hi1316 (T i : ℕ) : ℤ := if i=0 then 6/(T:ℤ) else 6/(i:ℤ)

def unit1316 (P H : ℤ) (c d i j : ℕ) : ℕ :=
  if i=0 ∧ j=0 then 1 else max 1 (left1302 P c d H).toNat

def lower1316 (W : ℕ) (P : ℤ) (j : ℕ) : ℤ :=
  if j=0 then 0 else max 0 (W-P*j)
def upper1316 (W : ℕ) (P : ℤ) (i : ℕ) : ℤ :=
  if i=0 then W else min (W:ℤ) (P*i)

def checks1316 (n T : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a split : Bool)
    (L H F G E U V J : ℤ) :=
  ∀ i j : Fin T,
    let W := unit1316 P H c d i j
    let l := lower1316 W P j
    let h := upper1316 W P i
    let k := if i.val=0 ∧ j.val=0 then 419 else 599
    let test := fun u r w => test1302 k n 6 u m P c d a L H
      (low1316 i) (hi1316 T i) (low1316 j) (hi1316 T j) r w F G E U V J
    l ≤ h → if split then test (2*W) (2*l) (l+h) ∧ test (2*W) (l+h) (2*h) else test W l h

def mid1316 (c d : ℕ) (a : Bool) (L H : ℤ) :=
  checks1316 (if c+d=0 then (if L=20 then 16 else 15) else if c+d=1 then 12 else 10) 3 2 30 c d a false L H
    (-11434469000) 26474613000 2704583000 61479030 (-845400220) (-183344870)

def high1316 (c d : ℕ) (a : Bool) (L H : ℤ) :=
  checks1316 (if c+d=0 then (if L=30 then 15 else if L=40 then 14 else 12) else 10) 2 3 50 c d a (decide (c+d=0) && !a) L H
    (-4808662000) 2888234000 (-1290405000) (-50848340) 263811620 13904050
end Gap

open Finset
namespace Gap

lemma choose1318 {T : ℕ} (ht : T=2 ∨ T=3) {P : ℤ} {t x : ℝ} (a : axis1239 (P/100) t x) :
    0 ≤ t ∧ ∃ u : ℝ, x=t*u ∧ ∃ i : Fin T, (i.val ≠ 0 → 100*t ≤ P*i.val) ∧
      6*u ∈ Set.Icc (low1316 i:ℝ) (hi1316 T i) := by
  obtain ⟨u,e,h,v⟩ := axis1265 a T (by omega)
  refine ⟨h,u,e,?_⟩
  rcases v with v|⟨i,hi,lt,g⟩
  · obtain ⟨l,r⟩ := v
    refine ⟨⟨0,by omega⟩,by simp,?_⟩
    rcases ht with rfl|rfl <;> norm_num [Set.mem_Icc,low1316,hi1316] at r ⊢ <;>
      constructor <;> linarith
  have b := a.1.2
  rw [e,g] at b
  refine ⟨⟨i,lt⟩,?_,?_⟩
  · intro _
    have c : i=1 ∨ i=2 := by omega
    rcases c with rfl|rfl <;> norm_num at b ⊢ <;> linarith
  · have c : i=1 ∨ i=2 := by omega
    rcases c with rfl|rfl <;> norm_num [Set.mem_Icc,low1316,hi1316,g]

end Gap

open Finset
namespace Gap

lemma angle1319 {P H : ℤ} {c d i j : ℕ} {t w b q : ℝ} (p : 1 ≤ P)
    (hi : i ≠ 0 → 100*t ≤ P*i) (hj : j ≠ 0 → 100*w ≤ P*j)
    (hb : b ≤ H) (sum : 100*(t+w)=100-b-(c+d:ℝ)*P)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (eq : q*(t+w)=t) :
    let W := unit1316 P H c d i j
    W*q ∈ Set.Icc (lower1316 W P j:ℝ) (upper1316 W P i) := by
  let W := unit1316 P H c d i j
  have bound : W=1 ∨ (W:ℝ) ≤ 100*(t+w) := by
    unfold W unit1316
    split
    · exact .inl rfl
    by_cases h : left1302 P c d H ≤ 1
    · left;omega
    right
    rw [max_eq_right (by omega : 1 ≤ (left1302 P c d H).toNat),sum]
    have z : ((left1302 P c d H).toNat:ℝ)=(left1302 P c d H:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ left1302 P c d H)
    rw [z]
    unfold left1302
    push_cast
    linarith
  have cut (x r : ℝ) (n : ℕ) (nz : n ≠ 0) (hn : 100*x ≤ P*n)
      (lo : 0 ≤ r) (up : r ≤ 1) (er : r*(t+w)=x) : W*r ≤ P*n := by
    rcases bound with h|h
    · rw [h,Nat.cast_one,one_mul]
      exact up.trans (one_le_mul_of_one_le_of_one_le (by exact_mod_cast p)
        (by exact_mod_cast (show 1 ≤ n by omega)))
    exact (mul_le_mul_of_nonneg_right h lo).trans (by linarith)
  have hz : (0:ℝ) ≤ W*q := mul_nonneg (by positivity) hq.1
  have hw : (W:ℝ)*q ≤ W := mul_le_of_le_one_right (by positivity) hq.2
  change W*q ∈ Set.Icc (lower1316 W P j:ℝ) (upper1316 W P i)
  constructor
  · unfold lower1316
    split
    · simpa only [Int.cast_zero]
    next z =>
      have u := cut w (1-q) j z (hj z) (sub_nonneg.mpr hq.2) (by linarith [hq.1]) (by linarith)
      push_cast
      exact max_le hz (by linarith)
  · unfold upper1316
    split
    · simpa only [Int.cast_natCast]
    next z =>
      push_cast
      exact le_min hw (cut t q i z (hi z) hq.1 hq.2 eq)

end Gap

open Finset
namespace Gap

def zone1326 (n : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (F G E U V J : ℤ) (b : ℝ) :=
  ∀ t w x y : ℝ, axis1239 (P/100) t x → axis1239 (P/100) w y →
    100*(t+w)=100-b-(c+d:ℝ)*P →
    expr1238 (n+1) t w x y (head1304 m P c d b a) +
    rem1235 (n+1) (t+w) (3*(100*(norm1207 m:ℝ))) +
    (err1227 m+(if a then 1-b/100 else 0-b/100)*(E+J*b)) +
    (c*tax1226 (F+U*b) (G+V*b) (P/100) 1+d*tax1226 (F+U*b) (G+V*b) (P/100) 0+
      t*(1-x)*(F+U*b+(G+V*b)*x)+w*(0-y)*(F+U*b+(G+V*b)*y)) < 0

lemma zoneEq1326 {n T : ℕ} (ge : 10 ≤ n) (ht : T=2 ∨ T=3)
    {m : Fin 4} {P : ℤ} (pos : 1 ≤ P) {c d : ℕ} {a split : Bool}
    {L H F G E U V J : ℤ} (ok : checks1316 n T m P c d a split L H F G E U V J)
    {b : ℝ} (hb : b ∈ Set.Icc (L:ℝ) H) : zone1326 n m P c d a F G E U V J b := by
  intro t w x y ax ay sum
  obtain ⟨pt,u,rfl,i,lt,hu⟩ := choose1318 ht ax
  obtain ⟨pw,v,rfl,j,lw,hv⟩ := choose1318 ht ay
  obtain ⟨q,hq,eq⟩ := share1315 pt pw
  let W := unit1316 P H c d i j
  let l := lower1316 W P j
  let h := upper1316 W P i
  have ang : W*q ∈ Set.Icc (l:ℝ) h := angle1319 pos lt lw hb.2 sum hq eq
  have z := ok i j (by exact_mod_cast ang.1.trans ang.2)
  have g : target1313 n m P c d a F G E U V J b t w u v < 0 := by
    split at z
    · rcases le_total (2*W*q) (l+h:ℝ) with h1|h1
      · refine local1314 ge z.1 hb (by simpa) (by simpa) ?_ eq (by linarith) sum
        push_cast
        exact ⟨by linarith [ang.1],h1⟩
      · refine local1314 ge z.2 hb (by simpa) (by simpa) ?_ eq (by linarith) sum
        push_cast
        exact ⟨h1,by linarith [ang.2]⟩
    · exact local1314 ge z hb (by simpa) (by simpa) ang eq (by linarith) sum
  unfold target1313 actual1312 at g
  rw [← ite_sub]
  linarith only [g]

end Gap

open Finset
namespace Gap

lemma translate1327 {n : ℕ} {m : Fin 4} {P : ℤ} {c d : ℕ} {a : Bool}
    {F G E U V J : ℤ} {b : ℝ} (h : zone1326 n m P c d a F G E U V J (100*b)) :
    major1240 (P/100) (1-b) (act1181 b (if a then 1 else 0) (mat1227 m))
    (err1227 m+((if a then 1 else 0)-b)*(E+(100*J:ℝ)*b))
    (F+(100*U:ℝ)*b) (G+(100*V:ℝ)*b) 0 0 (3*(100*(norm1207 m:ℝ))) c d (n+1) := by
  intro t w x y ax ay sum
  have g := h t w x y ax ay (by linarith)
  unfold head1304 at g
  rw [show (100:ℝ)*b/100=b by ring,← ite_sub,
    show (U:ℝ)*(100*b)=100*U*b by ring,show (V:ℝ)*(100*b)=100*V*b by ring,
    show (J:ℝ)*(100*b)=100*J*b by ring] at g
  simpa only [zero_mul,add_zero,sub_zero] using g

lemma finish1327 {n : ℕ} {m : Fin 4} {P : ℤ} {lo hi : ℝ} {F G E U V J : ℤ}
    (law : ∀ b : ℝ, b ∈ Set.Icc (100*lo) (100*hi) → ∀ a : Bool, ∀ c d : ℕ,
      c+d ≤ n → (c+d:ℝ)*P ≤ 100-b → ∃ k, zone1326 k m P c d a F G E U V J b) :
    topCheck1242 (P/100) lo hi n m F G E (100*U) (100*V) (100*J) := by
  intro b hb a bit c d le cap
  have h := law (100*b) ⟨by linarith [hb.1],by linarith [hb.2]⟩
  rcases bit with rfl|rfl
  · obtain ⟨k,t⟩ := h false c d le (by linarith)
    refine ⟨k+1,?_⟩
    have y := translate1327 (b:=b) t
    simpa only [Bool.false_eq_true,↓reduceIte] using y
  · obtain ⟨k,t⟩ := h true c d le (by linarith)
    refine ⟨k+1,?_⟩
    have y := translate1327 (b:=b) t
    simpa only [Bool.false_eq_true,↓reduceIte] using y

end Gap

open Finset
namespace Gap

def middle1328 :=
  ∀ c d : ℕ,c+d ≤ 2 → ∀ a : Bool, mid1316 c d a 20 25 ∧ mid1316 c d a 25 30

lemma mid1328 {c d : ℕ} {a : Bool} {L H : ℤ} (h : mid1316 c d a L H) {b : ℝ}
    (hb : b ∈ Set.Icc (L:ℝ) H) :
    ∃ k, zone1326 k 2 30 c d a (-11434469000) 26474613000 2704583000 61479030
      (-845400220) (-183344870) b := by
  unfold mid1316 at h
  refine ⟨_,zoneEq1326 ?_ (.inr rfl) (by decide) h hb⟩
  split_ifs <;> decide

lemma middleOk1328 (s : middle1328) :
    peak1229 (3/10) (1/5) (3/10) 2 (-11434469000) 26474613000 2704583000
      6147903000 (-84540022000) (-18334487000) := by
  have law : topCheck1242 (3/10) (1/5) (3/10) 2 2 (-11434469000) 26474613000 2704583000
      6147903000 (-84540022000) (-18334487000) := by
    have q := @finish1327 2 2 30 (1/5) (3/10) (-11434469000) 26474613000 2704583000
      61479030 (-845400220) (-183344870)
    norm_num only at q
    apply q
    intro b hb a c d le _
    obtain ⟨x,y⟩ := hb
    rcases le_total b 25 with l|l
    · exact mid1328 (s c d le a).1 (by norm_num [Set.mem_Icc];constructor <;> linarith)
    exact mid1328 (s c d le a).2 (by norm_num [Set.mem_Icc];constructor <;> linarith)
  apply topCheck1242_ok law <;> norm_num [Set.mem_Icc]

end Gap

open Finset
namespace Gap

def upper1329 :=
  ∀ c d : ℕ,c+d ≤ 1 → ∀ a : Bool, high1316 c d a 30 40 ∧ high1316 c d a 40 50 ∧
    (c+d=0 → high1316 c d a 50 52)

lemma high1329 {c d : ℕ} {a : Bool} {L H : ℤ} (h : high1316 c d a L H) {b : ℝ}
    (hb : b ∈ Set.Icc (L:ℝ) H) :
    ∃ k, zone1326 k 3 50 c d a (-4808662000) 2888234000 (-1290405000) (-50848340) 263811620 13904050 b := by
  unfold high1316 at h
  refine ⟨_,zoneEq1326 ?_ (.inl rfl) (by decide) h hb⟩
  split_ifs <;> decide

lemma upperOk1329 (s : upper1329) :
    peak1229 (1/2) (3/10) (103/200) 3 (-4808662000) 2888234000 (-1290405000)
      (-5084834000) 26381162000 1390405000 := by
  have law : topCheck1242 (1/2) (3/10) (103/200) 1 3 (-4808662000) 2888234000 (-1290405000)
      (-5084834000) 26381162000 1390405000 := by
    have q := @finish1327 1 3 50 (3/10) (103/200) (-4808662000) 2888234000 (-1290405000)
      (-50848340) 263811620 13904050
    norm_num only at q
    apply q
    intro b hb a c d le cap
    obtain ⟨x,y⟩ := hb
    rcases le_total b 40 with l|l
    · exact high1329 (s c d le a).1 (by norm_num [Set.mem_Icc];constructor <;> linarith)
    by_cases h : b ≤ 50
    · exact high1329 (s c d le a).2.1 (by norm_num [Set.mem_Icc];constructor <;> linarith)
    have hz : c+d=0 := by
      by_contra hn
      have z : (1:ℝ) ≤ (c+d:ℝ) := by exact_mod_cast (show 1 ≤ c+d by omega)
      linarith
    exact high1329 ((s c d le a).2.2 hz) (by norm_num [Set.mem_Icc];constructor <;> linarith)
  apply topCheck1242_ok law <;> norm_num [Set.mem_Icc]

-- Check these cells in sequence to bound the number of concurrent kernel checks.
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 8192 in
theorem checkedBands : light1227 ∧ middle1328 ∧ upper1329 := by
  have light1299 : light1227 := by
    have cells0_0_0 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 0 0 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_0_1 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 0 1 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_1_0 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 1 0 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_0_2 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 0 2 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_1_1 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 1 1 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_2_0 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 2 0 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_0_3 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 0 3 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_1_2 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 1 2 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_2_1 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 2 1 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_3_0 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 3 0 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_0_4 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 0 4 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_1_3 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 1 3 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_2_2 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 2 2 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_3_1 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 3 1 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_4_0 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 4 0 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_0_5 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 0 5 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_1_4 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 1 4 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_2_3 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 2 3 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_3_2 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 3 2 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_4_1 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 4 1 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells0_5_0 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 5 0 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_0_0 : row1290 1 (-437457) (-1007968) 0 427258 31189 0 0 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_0_1 : row1290 1 (-437457) (-1007968) 0 427258 31189 0 1 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_1_0 : row1290 1 (-437457) (-1007968) 0 427258 31189 1 0 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_0_2 : row1290 1 (-437457) (-1007968) 0 427258 31189 0 2 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_1_1 : row1290 1 (-437457) (-1007968) 0 427258 31189 1 1 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_2_0 : row1290 1 (-437457) (-1007968) 0 427258 31189 2 0 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_0_3 : row1290 1 (-437457) (-1007968) 0 427258 31189 0 3 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_1_2 : row1290 1 (-437457) (-1007968) 0 427258 31189 1 2 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_2_1 : row1290 1 (-437457) (-1007968) 0 427258 31189 2 1 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_3_0 : row1290 1 (-437457) (-1007968) 0 427258 31189 3 0 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_0_4 : row1290 1 (-437457) (-1007968) 0 427258 31189 0 4 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_1_3 : row1290 1 (-437457) (-1007968) 0 427258 31189 1 3 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_2_2 : row1290 1 (-437457) (-1007968) 0 427258 31189 2 2 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_3_1 : row1290 1 (-437457) (-1007968) 0 427258 31189 3 1 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_4_0 : row1290 1 (-437457) (-1007968) 0 427258 31189 4 0 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_0_5 : row1290 1 (-437457) (-1007968) 0 427258 31189 0 5 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_1_4 : row1290 1 (-437457) (-1007968) 0 427258 31189 1 4 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_2_3 : row1290 1 (-437457) (-1007968) 0 427258 31189 2 3 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_3_2 : row1290 1 (-437457) (-1007968) 0 427258 31189 3 2 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_4_1 : row1290 1 (-437457) (-1007968) 0 427258 31189 4 1 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    have cells1_5_0 : row1290 1 (-437457) (-1007968) 0 427258 31189 5 0 := by
      unfold row1290 pass1288 accept1276 pass1251
      decide +kernel
    constructor
    · have law : ∀ c d, c+d ≤ 5 → row1290 0 (-201643020) (-567661670) 394403936 310001494 0 c d := by
        intro c d h
        have cs : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by omega
        rcases cs with rfl|rfl|rfl|rfl|rfl|rfl
        · have ds : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
          rcases ds with rfl|rfl|rfl|rfl|rfl|rfl
          · exact cells0_0_0
          · exact cells0_0_1
          · exact cells0_0_2
          · exact cells0_0_3
          · exact cells0_0_4
          · exact cells0_0_5
        · have ds : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
          rcases ds with rfl|rfl|rfl|rfl|rfl
          · exact cells0_1_0
          · exact cells0_1_1
          · exact cells0_1_2
          · exact cells0_1_3
          · exact cells0_1_4
        · have ds : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
          rcases ds with rfl|rfl|rfl|rfl
          · exact cells0_2_0
          · exact cells0_2_1
          · exact cells0_2_2
          · exact cells0_2_3
        · have ds : d=0 ∨ d=1 ∨ d=2 := by omega
          rcases ds with rfl|rfl|rfl
          · exact cells0_3_0
          · exact cells0_3_1
          · exact cells0_3_2
        · have ds : d=0 ∨ d=1 := by omega
          rcases ds with rfl|rfl
          · exact cells0_4_0
          · exact cells0_4_1
        · have ds : d=0 := by omega
          rcases ds with rfl
          · exact cells0_5_0
      simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero] using plain1243_ok (allLow1297 law)
    · have law : ∀ c d, c+d ≤ 5 → row1290 1 (-437457) (-1007968) 0 427258 31189 c d := by
        intro c d h
        have cs : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by omega
        rcases cs with rfl|rfl|rfl|rfl|rfl|rfl
        · have ds : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
          rcases ds with rfl|rfl|rfl|rfl|rfl|rfl
          · exact cells1_0_0
          · exact cells1_0_1
          · exact cells1_0_2
          · exact cells1_0_3
          · exact cells1_0_4
          · exact cells1_0_5
        · have ds : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
          rcases ds with rfl|rfl|rfl|rfl|rfl
          · exact cells1_1_0
          · exact cells1_1_1
          · exact cells1_1_2
          · exact cells1_1_3
          · exact cells1_1_4
        · have ds : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
          rcases ds with rfl|rfl|rfl|rfl
          · exact cells1_2_0
          · exact cells1_2_1
          · exact cells1_2_2
          · exact cells1_2_3
        · have ds : d=0 ∨ d=1 ∨ d=2 := by omega
          rcases ds with rfl|rfl|rfl
          · exact cells1_3_0
          · exact cells1_3_1
          · exact cells1_3_2
        · have ds : d=0 ∨ d=1 := by omega
          rcases ds with rfl|rfl
          · exact cells1_4_0
          · exact cells1_4_1
        · have ds : d=0 := by omega
          rcases ds with rfl
          · exact cells1_5_0
      simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero] using plain1243_ok (allLow1297 law)
  have checked2 : middle1328 := by
    have ok2_0_0_0_20 : mid1316 0 0 false 20 25 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_0_0_0_25 : mid1316 0 0 false 25 30 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_0_0_1_20 : mid1316 0 0 true 20 25 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_0_0_1_25 : mid1316 0 0 true 25 30 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_0_1_0_20 : mid1316 0 1 false 20 25 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_0_1_0_25 : mid1316 0 1 false 25 30 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_0_1_1_20 : mid1316 0 1 true 20 25 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_0_1_1_25 : mid1316 0 1 true 25 30 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_1_0_0_20 : mid1316 1 0 false 20 25 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_1_0_0_25 : mid1316 1 0 false 25 30 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_1_0_1_20 : mid1316 1 0 true 20 25 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_1_0_1_25 : mid1316 1 0 true 25 30 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_0_2_0_20 : mid1316 0 2 false 20 25 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_0_2_0_25 : mid1316 0 2 false 25 30 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_0_2_1_20 : mid1316 0 2 true 20 25 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_0_2_1_25 : mid1316 0 2 true 25 30 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_1_1_0_20 : mid1316 1 1 false 20 25 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_1_1_0_25 : mid1316 1 1 false 25 30 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_1_1_1_20 : mid1316 1 1 true 20 25 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_1_1_1_25 : mid1316 1 1 true 25 30 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_2_0_0_20 : mid1316 2 0 false 20 25 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_2_0_0_25 : mid1316 2 0 false 25 30 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_2_0_1_20 : mid1316 2 0 true 20 25 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok2_2_0_1_25 : mid1316 2 0 true 25 30 := by
      unfold mid1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    intro c d h a
    have hc : c=0 ∨ c=1 ∨ c=2 := by omega
    rcases hc with rfl|rfl|rfl
    · have hd : d=0 ∨ d=1 ∨ d=2 := by omega
      rcases hd with rfl|rfl|rfl
      · cases a
        · exact ⟨ok2_0_0_0_20,ok2_0_0_0_25⟩
        · exact ⟨ok2_0_0_1_20,ok2_0_0_1_25⟩
      · cases a
        · exact ⟨ok2_0_1_0_20,ok2_0_1_0_25⟩
        · exact ⟨ok2_0_1_1_20,ok2_0_1_1_25⟩
      · cases a
        · exact ⟨ok2_0_2_0_20,ok2_0_2_0_25⟩
        · exact ⟨ok2_0_2_1_20,ok2_0_2_1_25⟩
    · have hd : d=0 ∨ d=1 := by omega
      rcases hd with rfl|rfl
      · cases a
        · exact ⟨ok2_1_0_0_20,ok2_1_0_0_25⟩
        · exact ⟨ok2_1_0_1_20,ok2_1_0_1_25⟩
      · cases a
        · exact ⟨ok2_1_1_0_20,ok2_1_1_0_25⟩
        · exact ⟨ok2_1_1_1_20,ok2_1_1_1_25⟩
    · have hd : d=0 := by omega
      rcases hd with rfl
      · cases a
        · exact ⟨ok2_2_0_0_20,ok2_2_0_0_25⟩
        · exact ⟨ok2_2_0_1_20,ok2_2_0_1_25⟩
  have checked3 : upper1329 := by
    have ok3_0_0_0_30 : high1316 0 0 false 30 40 := by
      unfold high1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok3_0_0_0_40 : high1316 0 0 false 40 50 := by
      unfold high1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok3_0_0_0_50 : high1316 0 0 false 50 52 := by
      unfold high1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok3_0_0_1_30 : high1316 0 0 true 30 40 := by
      unfold high1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok3_0_0_1_40 : high1316 0 0 true 40 50 := by
      unfold high1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok3_0_0_1_50 : high1316 0 0 true 50 52 := by
      unfold high1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok3_0_1_0_30 : high1316 0 1 false 30 40 := by
      unfold high1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok3_0_1_0_40 : high1316 0 1 false 40 50 := by
      unfold high1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok3_0_1_1_30 : high1316 0 1 true 30 40 := by
      unfold high1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok3_0_1_1_40 : high1316 0 1 true 40 50 := by
      unfold high1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok3_1_0_0_30 : high1316 1 0 false 30 40 := by
      unfold high1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok3_1_0_0_40 : high1316 1 0 false 40 50 := by
      unfold high1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok3_1_0_1_30 : high1316 1 0 true 30 40 := by
      unfold high1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    have ok3_1_0_1_40 : high1316 1 0 true 40 50 := by
      unfold high1316 checks1316 test1302 accept1276 pass1251
      decide +kernel
    intro c d h a
    have hc : c=0 ∨ c=1 := by omega
    rcases hc with rfl|rfl
    · have hd : d=0 ∨ d=1 := by omega
      rcases hd with rfl|rfl
      · cases a
        · exact ⟨ok3_0_0_0_30,ok3_0_0_0_40,fun _ => ok3_0_0_0_50⟩
        · exact ⟨ok3_0_0_1_30,ok3_0_0_1_40,fun _ => ok3_0_0_1_50⟩
      · cases a
        · exact ⟨ok3_0_1_0_30,ok3_0_1_0_40,fun hn => by omega⟩
        · exact ⟨ok3_0_1_1_30,ok3_0_1_1_40,fun hn => by omega⟩
    · have hd : d=0 := by omega
      rcases hd with rfl
      · cases a
        · exact ⟨ok3_1_0_0_30,ok3_1_0_0_40,fun hn => by omega⟩
        · exact ⟨ok3_1_0_1_30,ok3_1_0_1_40,fun hn => by omega⟩
  exact ⟨light1299, checked2, checked3⟩

end Gap

open OMA.S_mo_271115 Gap Finset
theorem mo271115_sol_h1 : OMA.R_mo_271115_R2.H1 := by
  intro n _ _ inst S sz
  obtain ⟨light1299, checked2, checked3⟩ := checkedBands
  have limits : bands1229 := ⟨middleOk1328 checked2,upperOk1329 checked3⟩
  have vert : vertical955 n := finish1178 (close1211 (light1227_ok light1299)
    (bands1229_ok limits).1 (bands1229_ok limits).2 n)
  let A := univ.filter fun j => 0 < (supportAt S j).card
  let V := fun i : A => supportAt S i.val
  have occ : ∀ i, 0 < (V i).card := fun i => (mem_filter.mp i.property).2
  have total : ∑ i, (V i).card = n := by
    rw [← sum_subtype A (fun j => Iff.rfl) (fun j => (supportAt S j).card)]
    unfold A
    rw [sum_filter_of_ne (by intro j _ h;exact Nat.pos_of_ne_zero h),support_sum,sz]
  obtain ⟨u,ok⟩ : ∃ u : A → Fin n, budget953 (fun x => ∑ i, if x+u i ∈ V i then 1 else 0) := by
    rcases selectors954 V occ total with h|h|⟨u,hu⟩
    · exact vert _ V occ total (.inl h)
    · exact vert _ V occ total (.inr h)
    · exact ⟨u,beta953 _ hu⟩
  let v : Shifts n := fun i => if h : i ∈ A then u ⟨i,h⟩ else 0
  let a : Shifts n := fun j => -v j
  let R := rowView S a
  have size : (fun x => (R x).card) = (fun x => ∑ i, if x+u i ∈ V i then 1 else 0) := by
    funext x
    unfold R a
    rw [loads955]
    let f := fun j => if x+v j ∈ supportAt S j then 1 else 0
    have mem : ∀ j ∈ univ, f j ≠ 0 → 0 < (supportAt S j).card := by
      intro j _ h
      by_cases hj : x+v j ∈ supportAt S j
      · exact card_pos.mpr ⟨_,hj⟩
      · simp [f,hj] at h
    rw [← sum_filter_of_ne mem, sum_subtype A (fun j => Iff.rfl) f]
    exact sum_congr rfl fun i _ => by simp [V,f,v,i.property]
  rw [← size] at ok
  have all : ∑ x, (R x).card = n := by
    rw [show R = supportAt (S.image (across a)) from rfl, support_sum,
      card_image_of_injective _ (across_inj a),sz]
  exact ⟨a,all,ok⟩

end OMAWrap_H1

-- === H2 (proofs/mo-271115.R2.H2.lean, 22 duplicate Gap.* decls removed) ===
section OMAWrap_H2

namespace Gap
def horizontal955 (n : ℕ) [NeZero n] : Prop :=
  ∀ R : Fin n → Finset (Fin n), (∑ x, (R x).card) = n → budget953 (fun x => (R x).card) →
    ∃ w, placed R (Finset.univ.filter fun x => 2 ≤ (R x).card) w

end Gap
open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def tight (S O T : Finset G) : Prop :=
  ∀ v, (∀ x ∈ S, x+v ∉ O) → ∀ a, (∀ t ∈ T, a+t ∉ O) →
    ∃ t ∈ T, ∃ y ∈ S, a+t = y+v

def cross (S O T : Finset G) : Finset G :=
  ((S ×ˢ T).image (fun z => z.1 - z.2)).filter (fun a => ∃ t ∈ T, a+t ∈ O)

lemma cross_ge_two {S O T : Finset G} (hs : Disjoint S O) (ht : 3 ≤ T.card)
    (lock : tight S O T) (a : G) (bad : a ∈ cross S O T) :
    2 ≤ (cross S O T).card := by
  by_contra! h
  have uniq := card_le_one.mp (show (cross S O T).card ≤ 1 by omega)
  obtain ⟨hit,u,hu,ho⟩ := mem_filter.mp bad
  obtain ⟨⟨x,t⟩,mem,e⟩ := mem_image.mp hit
  obtain ⟨hx,ht'⟩ := mem_product.mp mem
  change x-t=a at e
  have ax : a+t=x := by rw [←e,sub_add_cancel]
  have ne : u ≠ t := by
    intro he
    rw [he,ax] at ho
    exact disjoint_left.mp hs hx ho
  have only (z i j) (hz : z ∈ S) (hi : i ∈ T) (hj : j ∈ T) (hz' : z-i+j ∈ O) :
      z-i = a := by
    apply uniq (z-i) _ a bad
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(z,i),mem_product.mpr ⟨hz,hi⟩,rfl⟩,j,hj,hz'⟩
  have can (z) (hz : z ∈ S) : z+(t-u) ∉ O := by
    rw [show z+(t-u)=z-u+t by abel]
    intro h
    have hh := only z u t hz hu ht' h
    rw [←hh,sub_add_cancel] at ho
    exact disjoint_left.mp hs hz ho
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (T \ {t,u}).card by
    have l := card_le_card_sdiff_add_card (s:=T) (t:={t,u})
    rw [card_insert_of_notMem (by simpa using ne.symm),card_singleton] at l
    omega)
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hw
  obtain ⟨hw,wt,wu⟩ := hw
  have free (j) (hj : j ∈ T) : x-w+j ∉ O := by
    intro h
    exact wt (sub_right_inj.mp ((only x w j hx hw hj h).trans e.symm))
  obtain ⟨i,hi,y,hy,eq⟩ := lock _ can _ free
  have he : y-i+w=a+u := by
    rw [show y=x-w+i-(t-u) by rw [eq]; abel,←e]
    abel
  have hh := only y i w hy hi hw (he.symm ▸ ho)
  rw [hh] at he
  exact wu (add_left_cancel he)
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def diffSet (A T : Finset G) := (A ×ˢ T).image (fun z => z.1 - z.2)
def privateShifts (A O T : Finset G) := diffSet A T \ diffSet O T

lemma in_diff {A T : Finset G} {x : G} :
    x ∈ diffSet A T ↔ ∃ t ∈ T, x + t ∈ A := by
  constructor
  · intro h
    obtain ⟨⟨y,t⟩,m,e⟩ := mem_image.mp h
    obtain ⟨hy,ht⟩ := mem_product.mp m
    change y-t=x at e
    exact ⟨t,ht,by rwa [← e, sub_add_cancel]⟩
  · rintro ⟨t,ht,h⟩
    exact mem_image.mpr ⟨(x+t,t),mem_product.mpr ⟨h,ht⟩,add_sub_cancel_right _ _⟩

lemma cover_private {A O T : Finset G} (h : tight A O T) (v : G)
    (free : ∀ x ∈ A, x+v ∉ O) (R : Finset G)
    (same : ∀ x ∈ A, x+v ∈ R) :
    privateShifts A O T ⊆ diffSet R T := by
  intro x hx
  have he := (mem_sdiff.mp hx).2
  obtain ⟨t,ht,y,hy,eq⟩ := h v free x
    (fun t ht hit => he (in_diff.mpr ⟨t,ht,hit⟩))
  exact in_diff.mpr ⟨t,ht,eq.symm ▸ same y hy⟩

end Gap

namespace Gap
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def shifts (S O T : Finset G) :=
  (diffSet T T).filter (fun d => ∀ s ∈ S, s+d ∉ O)

theorem private_minus_shifts {S O T : Finset G} (h : tight S O T) :
    diffSet (privateShifts S O T) (shifts S O T) ⊆ diffSet S T := by
  intro x hx
  obtain ⟨d,hd,hp⟩ := in_diff.mp hx
  have he := (mem_sdiff.mp hp).2
  obtain ⟨t,ht,y,hy,eq⟩ := h d (mem_filter.mp hd).2 (x+d)
    (fun t ht hit => he (in_diff.mpr ⟨t,ht,hit⟩))
  rw [add_right_comm] at eq
  exact in_diff.mpr ⟨t,ht,(add_right_cancel eq).symm ▸ hy⟩

theorem clean_shifts {S O T : Finset G} {t : G} (ht : t ∈ T)
    (clean : ∀ s ∈ S, s-t ∉ cross S O T) :
    ∀ u ∈ T, u-t ∈ shifts S O T := by
  intro u hu
  refine mem_filter.mpr ⟨in_diff.mpr ⟨t,ht,by rwa [sub_add_cancel]⟩,?_⟩
  intro s hs ho
  apply clean s hs
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(s,t),mem_product.mpr ⟨hs,ht⟩,rfl⟩,u,hu,?_⟩
  rwa [show s-t+u=s+(u-t) by abel]

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem grow958 (A B X : Finset G) (ne : B.Nonempty)
    (sub : ∀ a ∈ A, ∀ b ∈ B, a-b ∈ X) :
    ∃ C D : Finset G, A ⊆ C ∧ D ⊆ B ∧ D.Nonempty ∧ A.card+B.card = C.card+D.card ∧
      (∀ a ∈ C, ∀ b ∈ D, a-b ∈ X) ∧ (∀ b ∈ D, ∀ d ∈ D, shift C b = shift C d) := by
  generalize eq : B.card = k
  induction k using Nat.strong_induction_on generalizing A B with
  | h k ih =>
    by_cases part : ∃ t : G, (A ∩ B.image (fun b => t-b)).Nonempty ∧ ¬ B.image (fun b => t-b) ⊆ A
    · obtain ⟨t,mt,nt⟩ := part
      let F := B.image fun b => t-b
      let E := B.filter fun b => t-b ∈ A
      have image : E.image (fun b => t-b) = A ∩ F := by
        ext x
        constructor
        · intro hx
          obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
          exact mem_inter.mpr ⟨(mem_filter.mp hb).2,mem_image_of_mem _ (mem_filter.mp hb).1⟩
        intro hx
        obtain ⟨a,hx⟩ := mem_inter.mp hx
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,a⟩,rfl⟩
      have inj : Function.Injective (fun b : G => t-b) := fun _ _ e => sub_right_inj.mp e
      have fs : F.card = k := (card_image_of_injective B inj).trans eq
      have es : E.card = (A ∩ F).card := (card_image_of_injective E inj).symm.trans (congrArg card image)
      have small : (A ∩ F).card < F.card := card_lt_card ⟨inter_subset_right,
        fun h => nt (h.trans inter_subset_left)⟩
      have good : ∀ a ∈ A ∪ F, ∀ b ∈ E, a-b ∈ X := by
        intro a ha b hb
        obtain ⟨mb,eb⟩ := mem_filter.mp hb
        rcases mem_union.mp ha with m|m
        · exact sub a m b mb
        obtain ⟨c,hc,rfl⟩ := mem_image.mp m
        rw [sub_right_comm]
        exact sub _ eb _ hc
      have pos : 0 < (A ∩ F).card := card_pos.mpr mt
      obtain ⟨C,D,hc,hd,dn,size,ub,closed⟩ := ih E.card (by omega) (A ∪ F) E
        (card_pos.mp (by omega)) good rfl
      have := card_union_add_card_inter A F
      exact ⟨C,D,subset_union_left.trans hc,hd.trans (filter_subset _ _),dn,by omega,ub,closed⟩
    refine ⟨A,B,Subset.rfl,Subset.rfl,ne,by omega,sub,?_⟩
    intro b hb d hd
    apply eq_of_subset_of_card_le _ (by simp)
    intro x hx
    rw [shift_mem] at hx ⊢
    let t := x+b+d
    have mem : x+b ∈ B.image (fun u => t-u) :=
      mem_image.mpr ⟨d,hd,add_sub_cancel_right _ _⟩
    have all : B.image (fun u => t-u) ⊆ A := by
      by_contra fail
      exact part ⟨t,⟨_,mem_inter.mpr ⟨hx,mem⟩⟩,fail⟩
    exact all (mem_image.mpr ⟨b,hb,by dsimp [t]; abel⟩)
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def fixes (A : Finset G) := univ.filter (fun d => shift A d = A)

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma fixed959 (C : Finset G) (d : G) : d ∈ fixes C ↔ ∀ x, x+d ∈ C ↔ x ∈ C := by
  simp only [fixes,mem_filter,mem_univ,true_and,Finset.ext_iff,shift_mem]

lemma dvd959 (C : Finset G) : (fixes C).card ∣ C.card := by
  let H := fixes C
  have zero : 0 ∈ H := (fixed959 C 0).mpr (by simp)
  have stab (d : G) (hd : d ∈ H) (x : G) : x+d ∈ H ↔ x ∈ H := by
    unfold H
    rw [fixed959,fixed959]
    simp only [← add_assoc, (fixed959 C d).mp hd]
  suffices ∀ Y : Finset G, (∀ d ∈ H, ∀ x, x+d ∈ Y ↔ x ∈ Y) → H.card ∣ Y.card from
    this C fun d hd => (fixed959 C d).mp hd
  intro Y
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    intro hy
    rcases Y.eq_empty_or_nonempty with h|⟨y,hy0⟩
    · simp [h]
    let W := shift H (-y)
    have sub : W ⊆ Y := by
      intro x hx
      rw [show W = shift H (-y) from rfl,shift_mem] at hx
      simpa [add_comm y] using (hy _ hx y).mpr hy0
    have yw : y ∈ W := by simpa [W] using zero
    have ss : Y \ W ⊂ Y := ⟨sdiff_subset, fun bad => (mem_sdiff.mp (bad hy0)).2 yw⟩
    have smaller := ih (Y \ W) ss (by
      intro d hd x
      simp only [W,mem_sdiff,shift_mem,hy d hd,add_right_comm x d (-y),stab d hd])
    have eq := card_sdiff_add_card_eq_card sub
    rw [← eq,show W=shift H (-y) from rfl,shift_size]
    exact dvd_add smaller dvd_rfl

lemma leave959 (C : Finset G) (b d : G) (ne : shift C b ≠ shift C d) :
    (fixes C).card ≤ (shift C b \ shift C d).card := by
  have bad : ¬shift C b ⊆ shift C d := fun h => ne (eq_of_subset_of_card_le h (by simp))
  obtain ⟨x,hx,hx'⟩ := not_subset.mp bad
  rw [shift_mem] at hx hx'
  refine card_le_card_of_injOn (fun a => x+a) ?_ (fun _ _ _ _ e => add_left_cancel e)
  intro a ha
  have f := (fixed959 C a).mp ha
  simp only [mem_coe,mem_sdiff,shift_mem,add_right_comm x a b,
    add_right_comm x a d,f,hx,hx',not_false_eq_true,and_self]
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem stable960 (A B X : Finset G) (z : 0 ∈ B)
    (sub : ∀ a ∈ A, ∀ b ∈ B, a-b ∈ X) (few : X.card ≤ A.card+3)
    (wide : (X.card ≤ A.card+2 ∧ 5 ≤ B.card) ∨ 7 ≤ B.card ∨ (6 ≤ B.card ∧ ¬3 ∣ X.card)) :
    ∃ C : Finset G, A ⊆ C ∧ C ⊆ X ∧ ∀ b ∈ B, shift C b = C := by
  obtain ⟨C,D,ac,db,⟨d,hd⟩,size,bound,fix⟩ := grow958 A B X ⟨0,z⟩ sub
  have inside : shift C d ⊆ X := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact bound y hy d hd
  have cx := card_le_card inside
  rw [shift_size] at cx
  have small : shift D d ⊆ fixes C := by
    intro t ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    refine (fixed959 C _).mpr fun x => ?_
    have e : x-d ∈ shift C b ↔ x-d ∈ shift C d := by rw [fix b hb d hd]
    simpa only [shift_mem,sub_add_cancel,show x-d+b=x+(b-d) by abel] using e
  have low := card_le_card small
  rw [shift_size] at low
  have high : X.card < A.card + (fixes C).card := by
    by_contra! h
    rcases wide with ⟨u,w⟩|u|⟨u,v⟩
    · omega
    · omega
    apply v
    rw [show X.card = C.card by omega,show 3 = (fixes C).card by omega]
    exact dvd959 C
  have all (b : G) (hb : b ∈ B) : shift C b = shift C d := by
    by_contra ne
    have big := leave959 C b d ne
    have subA : shift A b ⊆ shift C b := image_mono (fun x => x-b) ac
    have subX : shift A b ⊆ X := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact sub y hy b hb
    have un := card_le_card (union_subset subX inside)
    have cnt := card_union_add_card_inter (shift A b) (shift C d)
    have le := card_le_card (inter_subset_inter subA (Subset.refl (shift C d)))
    have eq := card_sdiff_add_card_inter (shift C b) (shift C d)
    simp only [shift_size] at cnt eq
    omega
  have eq : C = shift C d := by simpa [shift] using all 0 z
  exact ⟨C,ac,eq.symm ▸ inside,fun b hb => (all b hb).trans eq.symm⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem private70 (S O T : Finset G) (busy : (cross S O T).card ≤ 3) :
    (diffSet S T).card ≤ (privateShifts S O T).card + 3 := by
  have sub : diffSet S T ⊆ privateShifts S O T ∪ cross S O T := by
    intro x hx
    by_cases h : x ∈ diffSet O T
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,in_diff.mp h⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left busy _))

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem isolate961 (S O T : Finset G) (lock : tight S O T)
    (ht : 4 ≤ T.card) (busy : (cross S O T).card ≤ 3) (t : G) (mt : t ∈ T)
    (clean : ∀ s ∈ S, s-t ∉ cross S O T)
    (wide : ((diffSet S T).card ≤ (privateShifts S O T).card+2 ∧ 5 ≤ (shifts S O T).card) ∨
      7 ≤ (shifts S O T).card ∨ (6 ≤ (shifts S O T).card ∧ ¬3 ∣ (diffSet S T).card)) :
    cross S O T = ∅ := by
  have move := clean_shifts mt clean
  have z : 0 ∈ shifts S O T := by simpa using move t mt
  obtain ⟨C,ac,cx,stab⟩ := stable960 (privateShifts S O T) _ _ z
    (fun a ha b hb => private_minus_shifts lock (in_diff.mpr ⟨b,hb,by simpa using ha⟩))
    (private70 S O T busy) wide
  have same (u : G) (hu : u ∈ T) (x : G) : x+(u-t) ∈ C ↔ x ∈ C := by
    rw [← shift_mem,stab _ (move u hu)]
  have all : diffSet S T ⊆ C := by
    intro x hx
    obtain ⟨u,hu,h⟩ := in_diff.mp hx
    have mem : x+u-t ∈ diffSet S T := in_diff.mpr ⟨t,mt,by simpa using h⟩
    apply (same u hu x).mp
    rw [← add_sub_assoc]
    exact ac (mem_sdiff.mpr ⟨mem,fun bad => clean _ h (mem_filter.mpr ⟨mem,in_diff.mp bad⟩)⟩)
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx',u,hu,ho⟩ := mem_filter.mp hx
  have bound : T.card ≤ (cross S O T).card := by
    refine card_le_card_of_injOn (fun a => x+u-a) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
    intro a ha
    refine mem_filter.mpr ⟨cx ?_,a,ha,by simpa using ho⟩
    apply (same a ha _).mp
    rw [show x+u-a+(a-t) = x+(u-t) by abel]
    exact (same u hu _).mpr (all hx')
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def clean962 (S O T : Finset G) :=
  T.filter (fun t => ∀ s ∈ S, s-t ∉ cross S O T)

lemma many962 (S O T : Finset G) (busy : (cross S O T).card ≤ 3)
    (full : (diffSet S T).card = S.card*T.card) :
    T.card ≤ (clean962 S O T).card+3 := by
  let D := T \ clean962 S O T
  have bad (t : G) (ht : t ∈ D) : ∃ s ∈ S, s-t ∈ cross S O T := by
    obtain ⟨m,h⟩ := mem_sdiff.mp ht
    by_contra! no
    exact h (mem_filter.mpr ⟨m,no⟩)
  have pick (t : G) : ∃ s, t ∈ D → s ∈ S ∧ s-t ∈ cross S O T := by
    by_cases h : t ∈ D
    · obtain ⟨s,a,b⟩ := bad _ h
      exact ⟨s,fun _ => ⟨a,b⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using pick
  have inj := card_image_iff.mp (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product])
  have le : D.card ≤ (cross S O T).card := by
    refine card_le_card_of_injOn (fun t => f t-t) (fun t ht => (hf t ht).2) ?_
    intro x hx y hy e
    have m (t) (ht : t ∈ D) : (f t,t) ∈ S ×ˢ T :=
      mem_product.mpr ⟨(hf t ht).1,(mem_sdiff.mp ht).1⟩
    exact congrArg Prod.snd (inj (m x hx) (m y hy) e)
  have eq : D.card + (clean962 S O T).card = T.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

lemma limited962 (S O T : Finset G) (h : (shifts S O T).card ≤ T.card)
    (t : G) (ht : t ∈ clean962 S O T) : (clean962 S O T).card ≤ (fixes T).card := by
  have eq (a : G) (ha : a ∈ clean962 S O T) : shift T a = shifts S O T := by
    obtain ⟨ma,clean⟩ := mem_filter.mp ha
    apply eq_of_subset_of_card_le _ (by simpa using h)
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact clean_shifts ma clean u hu
  have sub : shift (clean962 S O T) t ⊆ fixes T := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    refine (fixed959 T _).mpr fun a => ?_
    have e : a-t ∈ shift T u ↔ a-t ∈ shift T t := by rw [eq u hu,eq t ht]
    simpa only [shift_mem,sub_add_cancel,show a-t+u=a+(u-t) by abel] using e
  simpa using card_le_card sub

lemma shared962 (S O T : Finset G) (ne : (cross S O T).Nonempty) :
    (fixes T).card ≤ (cross S O T).card := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨m,u,hu,ho⟩ := mem_filter.mp hx
  obtain ⟨v,hv,hs⟩ := in_diff.mp m
  refine card_le_card_of_injOn (fun d => x-d) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
  intro d hd
  have f := (fixed959 T d).mp hd
  refine mem_filter.mpr ⟨in_diff.mpr ⟨v+d,(f v).mpr hv,?_⟩,u+d,(f u).mpr hu,?_⟩
  · rwa [show x-d+(v+d)=x+v by abel]
  · rwa [show x-d+(u+d)=x+u by abel]
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem saving963 (S O T : Finset G) (ht : 5 ≤ T.card) (hs : S.card = T.card)
    (dis : Disjoint S O) (lock : tight S O T) (share : (cross S O T).Nonempty) :
    2*(diffSet S T).card + 4 ≤ 2*(S.card*T.card) + (cross S O T).card ∨
      (T.card = 6 ∧ (fixes T).card = 3 ∧ (cross S O T).card = 3 ∧ (diffSet S T).card = 36) := by
  obtain ⟨x,hx⟩ := share
  have two := cross_ge_two dis (by omega : 3 ≤ T.card) lock x hx
  have le : (diffSet S T).card ≤ S.card*T.card := by
    rw [← card_product]
    exact card_image_le
  by_cases a : 2*(diffSet S T).card + 4 ≤ 2*(S.card*T.card) + (cross S O T).card
  · exact .inl a
  right
  have full : (diffSet S T).card = S.card*T.card := by omega
  have few : (cross S O T).card ≤ 3 := by omega
  have many := many962 S O T few full
  obtain ⟨t,mt⟩ := card_pos.mp (show 0 < (clean962 S O T).card by omega)
  have limit : (shifts S O T).card ≤ T.card := by
    by_contra! h
    obtain ⟨m,c⟩ := mem_filter.mp mt
    have eq := isolate961 S O T lock (by omega) few t m c (.inr (by
      by_cases k : T.card = 5
      · right
        rw [full,hs,k]
        exact ⟨by omega,by decide⟩
      left; omega))
    rw [eq] at hx
    exact notMem_empty _ hx
  have bound := limited962 S O T limit t mt
  have low := shared962 S O T ⟨x,hx⟩
  have div := dvd959 T
  have six : T.card = 6 := by
    by_contra h
    rw [show T.card=5 by omega] at div
    rcases (show (fixes T).card=2 ∨ (fixes T).card=3 by omega) with e|e <;> rw [e] at div <;> omega
  exact ⟨six,by omega,by omega,by rw [full,hs,six]⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
lemma split964 (S O T : Finset G) :
    (diffSet S T).card = (privateShifts S O T).card + (cross S O T).card := by
  have eq : cross S O T = diffSet S T ∩ diffSet O T := by
    ext x
    rw [cross,mem_filter,mem_inter,in_diff (A:=O)]
    rfl
  rw [eq,privateShifts,card_sdiff_add_card_inter]

theorem near964 (S O T : Finset G) (ht : 5 ≤ T.card) (lock : tight S O T)
    (share : (cross S O T).Nonempty) (full : S.card*T.card ≤ (diffSet S T).card+1) :
    3 ≤ (cross S O T).card := by
  by_contra! h
  have eq := split964 S O T
  have clean : ∃ t ∈ T, ∀ s ∈ S, s-t ∉ cross S O T := by
    by_contra! bad
    let P := (S ×ˢ T).filter fun z => z.1-z.2 ∈ cross S O T
    have le : T.card ≤ P.card := by
      refine le_trans (card_le_card (t:=P.image Prod.snd) ?_) card_image_le
      intro t mt
      obtain ⟨s,ms,hx⟩ := bad t mt
      exact mem_image.mpr ⟨(s,t),mem_filter.mpr ⟨mem_product.mpr ⟨ms,mt⟩,hx⟩,rfl⟩
    have up : (privateShifts S O T).card ≤ ((S ×ˢ T) \ P).card := by
      refine le_trans (card_le_card (t:=((S ×ˢ T) \ P).image (fun z => z.1-z.2)) ?_) card_image_le
      intro x hx
      obtain ⟨m,free⟩ := mem_sdiff.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp m
      refine mem_image.mpr ⟨z,mem_sdiff.mpr ⟨hz,?_⟩,rfl⟩
      intro hc
      exact free (in_diff.mpr (mem_filter.mp (mem_filter.mp hc).2).2)
    have count : ((S ×ˢ T) \ P).card + P.card = S.card*T.card := by
      rw [card_sdiff_add_card_eq_card (filter_subset _ _),card_product]
    omega
  obtain ⟨t,mt,free⟩ := clean
  have sub : shift T t ⊆ shifts S O T := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact clean_shifts mt free u hu
  have enough := card_le_card sub
  rw [shift_size] at enough
  have none := isolate961 S O T lock (by omega) (by omega) t mt free (.inl ⟨by omega,by omega⟩)
  exact share.ne_empty none

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem six965 (S O T : Finset G) (lock : tight S O T)
    (ht : T.card = 6) (hs : S.card = T.card) (per : (fixes T).card = 3)
    (busy : (cross S O T).card = 3) (full : (diffSet S T).card = 36)
    (x : G) (hx : x ∈ cross S O T) : 2 ≤ (hit T O x).card := by
  obtain ⟨mx,u,hu,ho⟩ := mem_filter.mp hx
  obtain ⟨v,hv,ms⟩ := in_diff.mp mx
  have inj := card_image_iff.mp (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product,hs,ht])
  have unique (w : G) (hw : w ∈ T) (h : x+w ∈ S) : w = v := by
    have le : (x+w,w) ∈ S ×ˢ T := mem_product.mpr ⟨h,hw⟩
    have ri : (x+v,v) ∈ S ×ˢ T := mem_product.mpr ⟨ms,hv⟩
    exact congrArg Prod.snd (inj le ri (by simp))
  have coset : (fixes T).image (fun a => x-a) = cross S O T := by
    apply eq_of_subset_of_card_le _ (by
      rw [card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h),per,busy])
    intro y hy
    obtain ⟨a,ma,rfl⟩ := mem_image.mp hy
    have f := (fixed959 T a).mp ma
    refine mem_filter.mpr ⟨in_diff.mpr ⟨v+a,(f v).mpr hv,?_⟩,u+a,(f u).mpr hu,?_⟩
    · rwa [show x-a+(v+a)=x+v by abel]
    · rwa [show x-a+(u+a)=x+u by abel]
  obtain ⟨d,hd,dne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset G).card < (fixes T).card by rw [per,card_singleton];decide)
  have pd := (fixed959 T d).mp hd
  let e := u+d-v
  by_contra! h
  have free (z : G) (hz : z ∈ S) : z+e ∉ O := by
    intro collision
    have mem : z-v ∈ cross S O T := mem_filter.mpr
      ⟨in_diff.mpr ⟨v,hv,by simpa using hz⟩,u+d,(pd u).mpr hu,by
        rw [show z-v+(u+d)=z+e by unfold e; abel]; exact collision⟩
    rw [← coset] at mem
    obtain ⟨a,ha,eq⟩ := mem_image.mp mem
    have vw : v-a ∈ T := ((fixed959 T a).mp ha (v-a)).mp (by simpa using hv)
    have ez : x+(v-a) = z := by rw [show x+(v-a)=x-a+v by abel,eq,sub_add_cancel]
    have w := unique _ vw (ez.symm ▸ hz)
    rw [w] at ez
    rw [← ez,show x+v+e=x+(u+d) by unfold e; abel] at collision
    have eqd := card_le_one.mp (show (hit T O x).card ≤ 1 by omega)
      _ (show u+d ∈ hit T O x from mem_filter.mpr ⟨(pd u).mpr hu,by rwa [add_comm]⟩)
      _ (show u ∈ hit T O x from mem_filter.mpr ⟨hu,by rwa [add_comm]⟩)
    exact dne (mem_singleton.mpr (add_left_cancel (eqd.trans (add_zero u).symm)))
  let R := S.image fun a => a+e
  have sub := cover_private lock e free R fun a ha => mem_image_of_mem _ ha
  have rsize : R.card = S.card := card_image_of_injective _ (fun _ _ p => add_right_cancel p)
  have more : T.card ≤ (cross R O T).card := by
    refine card_le_card_of_injOn (fun a => x+u-a) ?_ (fun _ _ _ _ h => sub_right_inj.mp h)
    intro a ha
    refine mem_filter.mpr ⟨in_diff.mpr ⟨a+d,(pd a).mpr ha,?_⟩,a,ha,by simpa using ho⟩
    exact mem_image.mpr ⟨x+v,ms,by change x+v+(u+d-v)=x+u-a+(a+d); abel⟩
  have le : (privateShifts S O T).card ≤ (privateShifts R O T).card :=
    card_le_card (fun _ h => mem_sdiff.mpr ⟨sub h,(mem_sdiff.mp h).2⟩)
  have ub : (diffSet R T).card ≤ 36 := by
    rw [← show R.card*T.card = 36 by rw [rsize,hs,ht],← card_product]
    exact card_image_le
  have p := split964 S O T
  have q := split964 R O T
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def share966 (w z : ℕ) := min 6 (if w+z ≤ 1 then 6*w else if w+z = 2 then 3*w else 2*w)
def charge966 (S O T : Finset G) := ∑ x, share966 (hit T S x).card (hit T O x).card

omit [Fintype G] in
lemma positive966 (T S : Finset G) (x : G) : 0 < (hit T S x).card ↔ x ∈ diffSet S T := by
  simp only [card_pos,Finset.Nonempty,hit,mem_filter,in_diff,add_comm x]

theorem cost966 (S O T : Finset G) (r : ℕ) (hr : 1 ≤ r) (rr : r ≤ 2)
    (many : ∀ x ∈ cross S O T, r ≤ (hit T O x).card) :
    charge966 S O T + (2+r)*(cross S O T).card ≤
      4*(diffSet S T).card + 2*(S.card*T.card) := by
  have b (x : G) :
      share966 (hit T S x).card (hit T O x).card + (2+r)*(if x ∈ cross S O T then 1 else 0) ≤
      4*(if x ∈ diffSet S T then 1 else 0)+2*(hit T S x).card := by
    have pos := positive966 T S x
    unfold share966
    by_cases h : x ∈ cross S O T
    · have h' : x ∈ diffSet S T := (mem_filter.mp h).1
      have m := many x h
      rw [if_pos h,if_pos h',mul_one,mul_one]
      have := pos.mpr h'
      split_ifs <;> omega
    simp only [if_neg h,mul_zero,← pos]
    split_ifs <;> omega
  have count (V : Finset G) : (∑ x, if x ∈ V then 1 else 0 : ℕ) = V.card := by
    rw [← card_filter]; simp
  have mass : (∑ x, (hit T S x).card) = S.card*T.card := by
    simpa [mul_comm] using (anchor_count T S fun _ => 1).symm
  have le := sum_le_sum (s:=univ) (fun x _ => b x)
  simp only [sum_add_distrib,← mul_sum,count,mass] at le
  exact le

theorem charge_bound966 (S O T : Finset G) (ht : 5 ≤ T.card) (hs : S.card = T.card)
    (dis : Disjoint S O) (lock : tight S O T) (share : (cross S O T).Nonempty) :
    charge966 S O T + 12 ≤ 6*(S.card*T.card) := by
  have basic := cost966 S O T 1 le_rfl (by decide) (fun x hx =>
    (positive966 T O x).mpr (in_diff.mpr (mem_filter.mp hx).2))
  have plain : charge966 S O T ≤ 6*(diffSet S T).card := by
    have red (x : G) : share966 (hit T S x).card (hit T O x).card ≤
        6*(if x ∈ diffSet S T then 1 else 0) := by
      have p := positive966 T S x
      unfold share966
      simp only [← p]
      split_ifs <;> omega
    have eq : (∑ x, if x ∈ diffSet S T then 1 else 0 : ℕ) = (diffSet S T).card := by
      rw [← card_filter];simp
    exact (sum_le_sum (s:=univ) (fun x _ => red x)).trans (by rw [← mul_sum,eq])
  rcases saving963 S O T ht hs dis lock share with ok|⟨six,per,busy,full⟩
  · by_cases near : S.card*T.card ≤ (diffSet S T).card+1
    · have := near964 S O T ht lock share near
      have le : (diffSet S T).card ≤ S.card*T.card := by rw [← card_product]; exact card_image_le
      omega
    omega
  have more := cost966 S O T 2 (by decide) le_rfl (six965 S O T lock six hs per busy full)
  rw [hs,six] at more ⊢
  omega
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma votes967 (A : Finset I) (w z : I → ℕ) (u : ℕ) (pos : 0 < u)
    (many : u ≤ ∑ i ∈ A, w i) (same : ∀ i ∈ A, w i + z i = u) :
    6 ≤ ∑ i ∈ A, share966 (w i) (z i) := by
  by_contra! h
  let c := if u ≤ 1 then 6 else if u = 2 then 3 else 2
  have enough : 6 ≤ c*u := by unfold c;split_ifs <;> omega
  have eq : ∑ i ∈ A, share966 (w i) (z i) = c * ∑ i ∈ A, w i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have lt := lt_of_le_of_lt (single_le_sum (f:=fun i => share966 (w i) (z i))
      (fun _ _ => Nat.zero_le _) hi) h
    unfold share966 at lt ⊢
    rw [same i hi] at lt ⊢
    rw [min_eq_right (by omega)]
    unfold c
    split_ifs <;> rfl
  exact (not_lt_of_ge (enough.trans (Nat.mul_le_mul_left c many))) (eq ▸ h)

theorem covered967 (A : Finset I) (R : I → Finset G) (U B T : Finset G)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ B ∪ A.biUnion R)
    (fail : ∀ x, x ∈ diffSet U T) :
    6 * Fintype.card G ≤ 6*(B.card*T.card) + ∑ i ∈ A, charge966 (R i) (U \ R i) T := by
  have atx (x : G) : 6 ≤ 6*(hit T B x).card +
      ∑ i ∈ A, share966 (hit T (R i) x).card (hit T (U \ R i) x).card := by
    by_cases b : 0 < (hit T B x).card
    · omega
    have pos := (positive966 T U x).mpr (fail x)
    refine Nat.le_add_left_of_le (votes967 A _ _ _ pos ?_ ?_)
    · refine le_trans (card_le_card ?_) (card_biUnion_le (s:=A) (t:=fun i => hit T (R i) x))
      intro y hy
      obtain ⟨my,h⟩ := mem_filter.mp hy
      rcases mem_union.mp (cover h) with e|e
      · exact (b (card_pos.mpr ⟨y,mem_filter.mpr ⟨my,e⟩⟩)).elim
      obtain ⟨i,hi,ri⟩ := mem_biUnion.mp e
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨my,ri⟩⟩
    intro i hi
    have eq : hit T (U \ R i) x = hit T U x \ hit T (R i) x := by
      ext y
      simp only [hit,mem_filter,mem_sdiff]
      tauto
    rw [eq,add_comm]
    apply card_sdiff_add_card_eq_card
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,sub i hi (mem_filter.mp hy).2⟩
  have le := sum_le_sum (s:=univ) (fun x _ => atx x)
  have mass : (∑ x, (hit T B x).card) = B.card*T.card := by
    simpa [mul_comm] using (anchor_count T B fun _ => 1).symm
  rw [sum_const,card_univ,smul_eq_mul,mul_comm,sum_add_distrib,← mul_sum,mass,sum_comm] at le
  exact le
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem plain968 (S O T : Finset G) : charge966 S O T ≤ 6*(diffSet S T).card := by
  have red (x : G) : share966 (hit T S x).card (hit T O x).card ≤
      6*(if x ∈ diffSet S T then 1 else 0) := by
    have p := positive966 T S x
    unfold share966
    simp only [← p]
    split_ifs <;> omega
  have eq : (∑ x, if x ∈ diffSet S T then 1 else 0 : ℕ) = (diffSet S T).card := by
    rw [← card_filter];simp
  exact (sum_le_sum (s:=univ) (fun x _ => red x)).trans (by rw [← mul_sum,eq])

def costly968 (S O T : Finset G) : Prop :=
  cross S O T = ∅ ∧ T.card*T.card ≤ (diffSet S T).card + 1

theorem obstruction968 (A : Finset I) (R : I → Finset G) (U B T : Finset G)
    (ht : 5 ≤ T.card) (size : ∀ i ∈ A, (R i).card = T.card)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ B ∪ A.biUnion R)
    (fail : ∀ x, x ∈ diffSet U T) (locked : ∀ i ∈ A, tight (R i) (U \ R i) T)
    (room : B.card*T.card+(A.card+1)*(T.card*T.card-2) ≤ Fintype.card G) :
    ∃ D : Finset I, D ⊆ A ∧ T.card+1 < D.card ∧ ∀ i ∈ D, costly968 (R i) (U \ R i) T := by
  classical
  let D := A.filter fun i => costly968 (R i) (U \ R i) T
  refine ⟨D,filter_subset _ _,?_,fun i hi => (mem_filter.mp hi).2⟩
  have large := Nat.mul_le_mul ht ht
  have point (i : I) (hi : i ∈ A) :
      charge966 (R i) (U \ R i) T ≤ 6*(T.card*T.card-2) + 12*(if i ∈ D then 1 else 0) := by
    have le : (diffSet (R i) T).card ≤ T.card*T.card := by
      refine le_trans card_image_le ?_
      rw [card_product,size i hi]
    have cap := plain968 (R i) (U \ R i) T
    by_cases h : i ∈ D
    · rw [if_pos h];omega
    rw [if_neg h]
    rcases (cross (R i) (U \ R i) T).eq_empty_or_nonempty with e|e
    · have small : ¬ T.card*T.card ≤ (diffSet (R i) T).card + 1 :=
        fun q => h (mem_filter.mpr ⟨hi,e,q⟩)
      omega
    have b := charge_bound966 _ _ _ ht (size i hi) (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h) (locked i hi) e
    rw [size i hi] at b
    omega
  have eq : (∑ i ∈ A, if i ∈ D then 1 else 0 : ℕ) = D.card := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _)]
  have sum := (covered967 A R U B T sub cover fail).trans
    (Nat.add_le_add_left (sum_le_sum point) _)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,eq,
    show A.card*(6*(T.card*T.card-2))=6*(A.card*(T.card*T.card-2)) by ac_rfl] at sum
  rw [Nat.add_mul,one_mul] at room
  have q := Nat.mul_le_mul_right T.card (show 5 ≤ T.card from ht)
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma torsion974 (X : Finset G) (d : G) (h : ∀ x ∈ X, x+d ∈ X) :
    X.card • d = 0 := by
  have eq : X.image (fun x => x+d) = X := eq_of_subset_of_card_le
    (by intro y hy;obtain ⟨x,hx,rfl⟩ := mem_image.mp hy;exact h x hx)
    (card_image_of_injective X (fun _ _ e => add_right_cancel e)).symm.le
  have s := sum_image (f:=fun a : G => a) (s:=X) (g:=fun x => x+d)
    (fun _ _ _ _ e => add_right_cancel e)
  rw [eq,sum_add_distrib,sum_const] at s
  exact add_left_cancel (s.symm.trans (add_zero _).symm)

lemma isolated974 (S O T : Finset G) (lock : tight S O T) (clear : cross S O T = ∅)
    (u : G) (hu : u ∈ T) (t : G) (ht : t ∈ T) :
    (diffSet S T).card • (u-t) = 0 := by
  apply torsion974
  intro x hx
  have p : x ∈ privateShifts S O T := by
    refine mem_sdiff.mpr ⟨hx,fun bad => ?_⟩
    have m : x ∈ cross S O T := mem_filter.mpr ⟨hx,in_diff.mp bad⟩
    simp [clear] at m
  have free := clean_shifts (S:=S) (O:=O) hu (by simp [clear]) t ht
  exact private_minus_shifts lock (in_diff.mpr ⟨_,free,by rwa [show x+(u-t)+(t-u) = x by abel]⟩)

variable {n : ℕ} [NeZero n]

lemma val974 (x : Fin n) (k : ℕ) : (k • x).val = (k*x.val)%n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,Fin.val_add,ih,Nat.succ_mul,Nat.mod_add_mod]

def kernel974 (n q : ℕ) [NeZero n] := univ.filter (fun x : Fin n => q • x = 0)

lemma small974 (q : ℕ) (hq : 0 < q) : (kernel974 n q).card ≤ q := by
  have pos := NeZero.pos n
  refine le_trans (b := (range q).card) ?_ (card_range q).le
  refine card_le_card_of_injOn (fun x => q*x.val/n) ?_ ?_
  · intro x _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr (Nat.mul_lt_mul_of_pos_left x.isLt hq))
  intro x hx y hy e
  have eq (a : Fin n) (ha : a ∈ kernel974 n q) : q*a.val = n*(q*a.val/n) := by
    have h := (mem_filter.mp ha).2
    have z : q*a.val % n = 0 := by rw [← val974,h];rfl
    simpa [z] using (Nat.mod_add_div (q*a.val) n).symm
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq ((eq x hx).trans
    ((congrArg (n*·) e).trans (eq y hy).symm)))
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def rigid975 (X : Finset G) (q : ℕ) := ∀ a ∈ X, ∀ b ∈ X, q • (a-b) = 0

lemma diff975 {S T : Finset G} {q : ℕ} (a : rigid975 S q) (b : rigid975 T q) :
    rigid975 (diffSet S T) q := by
  intro x hx y hy
  obtain ⟨t,mt,ms⟩ := in_diff.mp hx
  obtain ⟨u,mu,mr⟩ := in_diff.mp hy
  rw [show x-y = ((x+t)-(y+u))-(t-u) by abel,smul_sub,a _ ms _ mr,b _ mt _ mu,sub_zero]

lemma stuck975 {S O T : Finset G} (lock : tight S O T) (clear : cross S O T = ∅)
    (e : G) (free : ∀ s ∈ S, s+e ∉ O) : (diffSet S T).card • e = 0 := by
  have neg : (diffSet S T).card • (-e) = 0 := by
    apply torsion974
    intro x hx
    obtain ⟨u,hu,y,hy,eq⟩ := lock e free x (fun t ht h => by
      have m : x ∈ cross S O T := mem_filter.mpr ⟨hx,t,ht,h⟩
      simp [clear] at m)
    apply in_diff.mpr
    exact ⟨u,hu,by rw [add_right_comm,eq,add_neg_cancel_right]; exact hy⟩
  simpa using neg

lemma clear975 {S O T : Finset G} (cs : cross S O T = ∅) {d : G} (hd : d ∈ diffSet S T)
    {t : G} (ht : t ∈ T) : d+t ∉ O := by
  intro ho
  have m : d ∈ cross S O T := mem_filter.mpr ⟨hd,t,ht,ho⟩
  simp [cs] at m

variable {n : ℕ} [NeZero n]

lemma filled975 {X : Finset (Fin n)} {q : ℕ} (h : rigid975 X q) (size : X.card = q)
    {x y : Fin n} (hx : x ∈ X) (same : q • (y-x) = 0) : y ∈ X := by
  have pos := card_pos.mpr (show X.Nonempty from ⟨x,hx⟩)
  have eq : shift X x = kernel974 n q := by
    apply eq_of_subset_of_card_le _ (by rw [shift_size,size];exact small974 _ (by omega))
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,h _ hw _ hx⟩
  have m : y-x ∈ shift X x := eq.symm ▸ (show y-x ∈ kernel974 n q from mem_filter.mpr ⟨mem_univ _,same⟩)
  simpa using m

theorem stack975 (S R T O P : Finset (Fin n)) (q : ℕ)
    (xs : (diffSet S T).card = q) (xr : (diffSet R T).card = q)
    (cs : cross S O T = ∅) (cr : cross R P T = ∅) (lock : tight R P T)
    (ro : R ⊆ O) (ps : P ⊆ S ∪ O)
    (a : rigid975 S q) (b : rigid975 R q) (c : rigid975 T q)
    (r : Fin n) (hr : r ∈ R) (t : Fin n) (ht : t ∈ T) :
    q ≤ (diffSet S R).card := by
  have empty (d : Fin n) (hd : d ∈ diffSet S T) : d+t ∉ O := clear975 cs hd ht
  rw [← xs]
  refine card_le_card_of_injOn (fun d => d+t-r) ?_ (fun _ _ _ _ h => add_right_cancel (sub_left_inj.mp h))
  intro d hd
  by_contra fail
  have free (u : Fin n) (hu : u ∈ R) : u+(d+t-r) ∉ P := by
    intro hp
    rcases mem_union.mp (ps hp) with m|m
    · exact fail (in_diff.mpr ⟨u,hu,by rwa [add_comm]⟩)
    have h := filled975 (diff975 a c) xs hd
      (show q • ((d+(u-r))-d) = 0 by rw [add_sub_cancel_left];exact b _ hu _ hr)
    exact empty _ h (by rwa [show d+(u-r)+t = u+(d+t-r) by abel])
  have e := stuck975 lock cr _ free
  rw [xr] at e
  have h := filled975 (diff975 a c) xs hd (show q • ((r-t)-d) = 0 by
    rw [show r-t-d = -(d+t-r) by abel,smul_neg,e,neg_zero])
  exact empty _ h (by rw [sub_add_cancel]; exact ro hr)
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def reps976 (S T : Finset G) (x : G) := ∑ s ∈ S, if s-x ∈ T then 1 else 0

omit [Fintype G] in
lemma positive976 (S T : Finset G) (x : G) : 0 < reps976 S T x ↔ x ∈ diffSet S T := by
  unfold reps976
  rw [← card_filter,card_pos,in_diff]
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨m,e⟩ := mem_filter.mp h
    exact ⟨s-x,e,by simpa using m⟩
  rintro ⟨t,m,h⟩
  exact ⟨x+t,mem_filter.mpr ⟨h,by simpa using m⟩⟩

lemma mass976 (S T : Finset G) : ∑ x ∈ diffSet S T, reps976 S T x = S.card*T.card := by
  have eq : diffSet S T = univ.filter (fun x => x ∈ diffSet S T) := by simp
  rw [eq,sum_filter_of_ne (by intro x _ h;exact (positive976 S T x).mp (Nat.pos_of_ne_zero h))]
  unfold reps976
  rw [sum_comm]
  have count (s : G) : (∑ x : G, if s-x ∈ T then 1 else 0 : ℕ) = T.card := by
    let e : Equiv.Perm G := ⟨fun x => s-x, fun x => s-x, by intro x; simp, by intro x; simp⟩
    have q := Equiv.sum_comp e (fun x => if x ∈ T then (1:ℕ) else 0)
    refine q.trans ?_
    rw [← card_filter];simp
  simp [count]

lemma double976 (S T : Finset G) (near : S.card*T.card = (diffSet S T).card + 1) :
    ∃ a ∈ diffSet S T, ∀ x ∈ diffSet S T, reps976 S T x = 1 + if x=a then 1 else 0 := by
  let D := diffSet S T
  have more : ∃ a ∈ D, 1 < reps976 S T a := by
    by_contra! h
    have le := sum_le_sum h
    simp only [D,mass976,sum_const,smul_eq_mul,mul_one] at le
    omega
  obtain ⟨a,ma,large⟩ := more
  let f := fun x => 1 + if x=a then 1 else 0
  have le (x : G) (hx : x ∈ D) : f x ≤ reps976 S T x := by
    have := (positive976 S T x).mpr hx
    by_cases h : x=a
    · subst x; simp [f];omega
    simp [f,h];omega
  have eq : ∑ x ∈ D, f x = ∑ x ∈ D, reps976 S T x := by
    rw [show (∑ x ∈ D, reps976 S T x) = D.card+1 from (mass976 S T).trans near]
    simp [f,sum_add_distrib,ma]
  refine ⟨a,ma,fun x hx => ?_⟩
  exact ((sum_eq_sum_iff_of_le le).mp eq x hx).symm
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem near977 (S R T : Finset (Fin n)) (q : ℕ)
    (xs : (diffSet S T).card = q) (xr : (diffSet R T).card = q)
    (one : S.card*T.card = q+1) (same : S.card=R.card) (st : S.card=T.card)
    (large : 4 ≤ T.card) (c : rigid975 T q) (m : rigid975 S q) (p : rigid975 R q) :
    (diffSet S R).card < q := by
  obtain ⟨a,ma,da⟩ := double976 S T (by omega)
  obtain ⟨b,mb,db⟩ := double976 R T (by rw [← same,xr,one])
  have move (s : Fin n) (hs : s ∈ S) : s+b-a ∈ R := by
    let x := s+b
    have left (u : Fin n) (hu : u ∈ S) :
        reps976 R T (x-u) = 1 + if u=s then 1 else 0 := by
      have mi : x-u ∈ diffSet R T := filled975 (diff975 p c) xr mb (by
        rw [show x-u-b=s-u by unfold x; abel]; exact m _ hs _ hu)
      simp only [db _ mi,show x-u=b ↔ u=s by rw [sub_eq_iff_eq_add];simp [x,add_comm,eq_comm]]
    have right (v : Fin n) (hv : v ∈ R) :
        reps976 S T (x-v) = 1 + if v=x-a then 1 else 0 := by
      obtain ⟨u,mu,h⟩ := in_diff.mp mb
      have m0 : s-u ∈ diffSet S T := in_diff.mpr ⟨u,mu,by simpa using hs⟩
      have mi : x-v ∈ diffSet S T := filled975 (diff975 m c) xs m0 (by
        rw [show x-v-(s-u)=b+u-v by unfold x; abel]; exact p _ h _ hv)
      simp only [da _ mi,show x-v=a ↔ v=x-a by rw [eq_sub_iff_add_eq,sub_eq_iff_eq_add];simp [add_comm,eq_comm]]
    have count : (∑ u ∈ S, reps976 R T (x-u)) = ∑ v ∈ R, reps976 S T (x-v) := by
      unfold reps976
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [show v-(x-u)=u-(x-v) by abel]
    rw [sum_congr rfl left,sum_congr rfl right] at count
    by_contra fail
    change x-a ∉ R at fail
    simp [sum_add_distrib,hs,fail,same] at count
  have high : reps976 S R (a-b) = S.card := by
    have all (s) (hs : s ∈ S) : s-(a-b) ∈ R := by rw [show s-(a-b)=s+b-a by abel]; exact move _ hs
    unfold reps976
    rw [← card_filter,filter_true_of_mem all]
  have pos : 0 < reps976 S R (a-b) := by omega
  have mem := (positive976 S R _).mp pos
  have bound : (∑ x ∈ (diffSet S R).erase (a-b), 1 : ℕ) ≤
      ∑ x ∈ (diffSet S R).erase (a-b), reps976 S R x :=
    sum_le_sum fun x hx => (positive976 S R x).mpr (mem_of_mem_erase hx)
  have total := mass976 S R
  rw [← add_sum_erase _ _ mem,high,← same,st] at total
  rw [sum_const,smul_eq_mul,mul_one] at bound
  rw [st] at one
  have e := card_erase_add_one mem
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

open scoped Classical in
noncomputable def rank978 (S : Finset G) :=
  if rigid975 S (S.card*S.card) then 0 else if rigid975 S (S.card*S.card-1) then 1 else 2

omit [DecidableEq G] in
lemma opposite978 (T : Finset G) (ht : 2 ≤ T.card) (q : ℕ)
    (lo : rigid975 T q) (hi : rigid975 T (q+1)) : False := by
  obtain ⟨a,ma,b,mb,ne⟩ := one_lt_card.mp ht
  have h := hi a ma b mb
  rw [succ_nsmul,lo _ ma _ mb,zero_add] at h
  exact ne (sub_eq_zero.mp h)

lemma product978 (S T : Finset G) (q : ℕ)
    (a : rigid975 S (q+1)) (b : rigid975 T q) :
    (diffSet S T).card = S.card*T.card := by
  rw [← card_product]
  apply card_image_of_injOn
  rintro ⟨x,u⟩ mx ⟨y,v⟩ my e
  obtain ⟨hx,hu⟩ := mem_product.mp mx
  obtain ⟨hy,hv⟩ := mem_product.mp my
  change x-u=y-v at e
  have eq : x-y=u-v := by rw [show x-y=x-u-(y-v)+(u-v) by abel,e,sub_self,zero_add]
  have z := a _ hx _ hy
  rw [eq,succ_nsmul,b _ hu _ hv,zero_add] at z
  exact Prod.ext (sub_eq_zero.mp (eq.trans z)) (sub_eq_zero.mp z)

lemma rank_rigid978 (S T : Finset G) (hs : S.card=T.card)
    (ord : rank978 S ≤ rank978 T) (q : ℕ) (size : (diffSet S T).card = q)
    (hi : q ≤ T.card*T.card) (lo : T.card*T.card ≤ q+1)
    (t : rigid975 T q) : rigid975 S q := by
  by_cases e : q=T.card*T.card
  · rw [e] at t ⊢
    unfold rank978 at ord
    rw [hs,if_pos t] at ord
    split at ord
    · assumption
    split at ord <;> omega
  have lt : T.card*T.card = q+1 := by omega
  unfold rank978 at ord
  rw [hs,lt,Nat.add_sub_cancel,if_pos t] at ord
  by_cases h : rigid975 S (q+1)
  · have := product978 S T q h t
    rw [hs,lt] at this
    omega
  by_contra no
  rw [if_neg h,if_neg no] at ord
  split at ord <;> omega

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem bound979 (D : Finset I) (R : I → Finset (Fin n)) (k : ℕ) (large : 4 ≤ k)
    (size : ∀ i ∈ D, (R i).card = k)
    (rigid : ∀ i ∈ D, rigid975 (R i) (k*k))
    (crossing : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → k*k ≤ (diffSet (R i) (R j)).card) :
    D.card ≤ k+1 := by
  let V := fun i => (diffSet (R i) (R i)).erase 0
  have count (i : I) (hi : i ∈ D) : k-1 ≤ (V i).card := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (R i).card by rw [size _ hi];omega)
    have sub : shift (R i) x ⊆ diffSet (R i) (R i) := by
      intro y hy
      exact in_diff.mpr ⟨x,hx,(shift_mem _ _ _).mp hy⟩
    have le := card_le_card sub
    rw [shift_size,size _ hi] at le
    unfold V
    have := card_erase_add_one (show 0 ∈ diffSet (R i) (R i) from in_diff.mpr ⟨x,hx,by simpa using hx⟩)
    omega
  have pair : Set.PairwiseDisjoint (D : Set I) V := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x h g
    obtain ⟨nz,h⟩ := mem_erase.mp h
    obtain ⟨a,ma,mx⟩ := in_diff.mp h
    obtain ⟨b,mb,my⟩ := in_diff.mp (mem_erase.mp g).2
    have le := crossing _ hi _ hj ne
    have eq : (diffSet (R i) (R j)).card = (R i ×ˢ R j).card :=
      le_antisymm card_image_le (by rw [card_product,size _ hi,size _ hj];exact le)
    have inj := card_image_iff.mp eq
    have e : (x+a,x+b) = (a,b) := inj
      (show (x+a,x+b) ∈ R i ×ˢ R j from mem_product.mpr ⟨mx,my⟩)
      (show (a,b) ∈ R i ×ˢ R j from mem_product.mpr ⟨ma,mb⟩)
      (show x+a-(x+b)=a-b by abel)
    exact nz (add_right_cancel ((Prod.mk.inj e).1.trans (zero_add a).symm))
  have sub : D.biUnion V ⊆ (kernel974 n (k*k)).erase 0 := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨nz,m⟩ := mem_erase.mp hx
    obtain ⟨a,ma,mx⟩ := in_diff.mp m
    have eq := rigid i hi _ mx _ ma
    rw [add_sub_cancel_right] at eq
    exact mem_erase.mpr ⟨nz,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  have nonzero : 0 ∈ kernel974 n (k*k) := mem_filter.mpr ⟨mem_univ _,smul_zero _⟩
  have b := card_le_card sub
  rw [card_biUnion pair] at b
  have low := (sum_le_sum count).trans b
  rw [sum_const,smul_eq_mul] at low
  have up := small974 (n:=n) (k*k) (by have := Nat.mul_le_mul large large;omega)
  have := card_erase_add_one nonzero
  by_contra! h
  have ge := Nat.mul_le_mul_right (k-1) (show k+2 ≤ D.card by omega)
  have e : (k+2)*(k-1)+(k+2)=(k+2)*k := by
    rw [← Nat.mul_succ, show (k-1).succ=k by omega]
  rw [Nat.add_mul k 2 k] at e
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem insert980 (A : Finset I) (R : I → Finset (Fin n)) (U B T : Finset (Fin n))
    (ht : 5 ≤ T.card) (size : ∀ i ∈ A, (R i).card = T.card)
    (ord : ∀ i ∈ A, rank978 (R i) ≤ rank978 T)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ B ∪ A.biUnion R)
    (dis : Set.PairwiseDisjoint (A : Set I) R)
    (fail : ∀ x, x ∈ diffSet U T) (locked : ∀ i ∈ A, tight (R i) (U \ R i) T)
    (room : B.card*T.card+(A.card+1)*(T.card*T.card-2) ≤ n) : False := by
  obtain ⟨D,da,big,rows⟩ := obstruction968 A R U B T ht size sub cover fail locked (by simpa using room)
  let k := T.card
  have info (i : I) (hi : i ∈ D) :
      let q := (diffSet (R i) T).card
      q ≤ k*k ∧ k*k ≤ q+1 ∧ rigid975 T q ∧ rigid975 (R i) q := by
    obtain ⟨clear,lo⟩ := rows i hi
    have le : (diffSet (R i) T).card ≤ k*k := by
      refine le_trans card_image_le ?_
      rw [card_product,size _ (da hi)]
    have t : rigid975 T (diffSet (R i) T).card := isolated974 _ _ _ (locked i (da hi)) clear
    exact ⟨le,lo,t,rank_rigid978 _ _ (size _ (da hi)) (ord _ (da hi)) _ rfl le lo t⟩
  obtain ⟨i0,m0⟩ := card_pos.mp (show 0 < D.card by omega)
  let q := (diffSet (R i0) T).card
  obtain ⟨high,low,tt,_⟩ := info i0 m0
  change q ≤ k*k at high
  change k*k ≤ q+1 at low
  change rigid975 T q at tt
  have same (i : I) (hi : i ∈ D) : (diffSet (R i) T).card = q := by
    obtain ⟨u,v,r,_⟩ := info i hi
    rcases lt_trichotomy (diffSet (R i) T).card q with a|a|a
    · exact (opposite978 T (by omega) _ r (by rwa [show (diffSet (R i) T).card + 1 = q by omega])).elim
    · exact a
    exact (opposite978 T (by omega) q tt (by rwa [show q+1 = (diffSet (R i) T).card by omega])).elim
  have rigidity (i : I) (hi : i ∈ D) : rigid975 (R i) q := by
    rw [← same i hi]; exact (info i hi).2.2.2
  have apart (i : I) (hi : i ∈ D) (j : I) (hj : j ∈ D) (ne : i ≠ j) :
      q ≤ (diffSet (R i) (R j)).card := by
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (R j).card by rw [size _ (da hj)];omega)
    obtain ⟨t,mt⟩ := card_pos.mp (show 0 < T.card by omega)
    refine stack975 _ _ T _ _ q (same i hi) (same j hj) (rows i hi).1 (rows j hj).1
      (locked j (da hj)) ?_ ?_ (rigidity i hi) (rigidity j hj) tt r hr t mt
    · intro x hx
      exact mem_sdiff.mpr ⟨sub j (da hj) hx,disjoint_left.mp (dis (da hj) (da hi) ne.symm) hx⟩
    intro x hx
    by_cases h : x ∈ R i
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  by_cases full : q=k*k
  · rw [full] at rigidity apart
    exact (not_le_of_gt big) (bound979 D R k (by omega) (fun i hi => size i (da hi)) rigidity apart)
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have a := size i (da hi)
  have b := size j (da hj)
  have e : (R i).card*T.card=q+1 := by rw [a]; change k*k=q+1;omega
  exact (not_lt_of_ge (apart i hi j hj ne)) (near977 _ _ T q (same i hi) (same j hj)
    e (a.trans b.symm) a (by omega) tt (rigidity i hi) (rigidity j hj))
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I]

lemma rank981 (S : Finset G) (d : G) : rank978 (shift S d) = rank978 S := by
  have eq (q : ℕ) : rigid975 (shift S d) q ↔ rigid975 S q := by
    constructor
    · intro h a ma b mb
      simpa only [sub_sub_sub_cancel_right] using h (a-d) (mem_image_of_mem _ ma)
        (b-d) (mem_image_of_mem _ mb)
    intro h a ma b mb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ma
    obtain ⟨y,hy,rfl⟩ := mem_image.mp mb
    rw [sub_sub_sub_cancel_right]
    exact h _ hx _ hy
  unfold rank978
  split_ifs with h g j k <;> simp only [shift_size,eq] at * <;> first | rfl | contradiction

def used981 (V : I → Finset G) (A : Finset I) (w : I → G) :=
  A.biUnion fun i => shift (V i) (w i)

lemma add981 (V : I → Finset G) (A : Finset I) (w : I → G) (old : placed V A w)
    (i : I) (d : G) (free : ∀ s ∈ V i, s+d ∉ used981 V A w) :
    placed V (insert i A) (Function.update w i (-d)) := by
  have away (j) (hj : j ∈ A) : Disjoint (shift (V i) (-d)) (shift (V j) (w j)) := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact free s hs (mem_biUnion.mpr ⟨j,hj,by simpa using h⟩)
  intro x hx y hy ne
  by_cases a : x=i
  · subst x
    rw [Function.update_self,Function.update_of_ne ne.symm]
    exact away _ ((mem_insert.mp hy).resolve_left ne.symm)
  by_cases b : y=i
  · subst y
    rw [Function.update_self,Function.update_of_ne a]
    exact (away _ ((mem_insert.mp hx).resolve_left a)).symm
  rw [Function.update_of_ne a,Function.update_of_ne b]
  exact old _ ((mem_insert.mp hx).resolve_left a) _ ((mem_insert.mp hy).resolve_left b) ne

theorem stuck981 (V : I → Finset G) (A : Finset I) (w : I → G) (old : placed V A w)
    (t : I) (bad : ¬∃ g, placed V (insert t A) g) :
    (∀ x, x ∈ diffSet (used981 V A w) (V t)) ∧
    ∀ i ∈ A, tight (shift (V i) (w i)) (used981 V A w \ shift (V i) (w i)) (V t) := by
  have fail (g : I → G) (p : placed V A g) (a : G) : ∃ u ∈ V t, u+a ∈ used981 V A g := by
    by_contra! h
    exact bad ⟨_,add981 V A g p t a h⟩
  constructor
  · intro x
    obtain ⟨u,hu,h⟩ := fail w old x
    exact in_diff.mpr ⟨u,hu,by rwa [add_comm]⟩
  intro i hi d free a miss
  let R := shift (V i) (w i)
  let O := used981 V A w \ R
  have inside (j) (hj : j ∈ A) (ne : j ≠ i) : shift (V j) (w j) ⊆ O :=
    fun x hx => mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,hj,hx⟩,disjoint_left.mp (old _ hj _ hi ne) hx⟩
  have prev : placed V (A.erase i) w := fun x hx y hy => old x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
  have f (s) (hs : s ∈ V i) : s+(d-w i) ∉ used981 V (A.erase i) w := by
    intro h
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp h
    obtain ⟨ne,m⟩ := mem_erase.mp hj
    exact free (s-w i) (mem_image_of_mem _ hs)
      (by rw [show s-w i+d=s+(d-w i) by abel]; exact inside _ m ne hx)
  have next := add981 V (A.erase i) w prev i (d-w i) f
  rw [insert_erase hi] at next
  obtain ⟨u,hu,h⟩ := fail _ next a
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp h
  by_cases e : j=i
  · subst j
    rw [Function.update_self] at hx
    obtain ⟨s,hs,eq⟩ := mem_image.mp hx
    refine ⟨u,hu,s-w i,mem_image_of_mem _ hs,?_⟩
    rw [add_comm a,← eq];abel
  rw [Function.update_of_ne e] at hx
  exact (miss u hu (by rw [add_comm]; exact inside _ hj e hx)).elim
end Gap

open Finset
namespace Gap

def layer983 (n : ℕ) [NeZero n] (j : ℕ) : Prop :=
  ∀ R : Fin n → Finset (Fin n), (∑ x, (R x).card) = n → budget953 (fun x => (R x).card) →
    (∃ w, placed R (univ.filter fun x => j+1 ≤ (R x).card) w) →
    ∃ w, placed R (univ.filter fun x => j ≤ (R x).card) w

end Gap
open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def exit989 (C : Finset G) (d b : G) := C.filter fun x => x-b+d ∉ C

lemma sz989 (C : Finset G) (d b : G) (e : shift C b ≠ shift C d) :
    (fixes C).card ≤ (exit989 C d b).card := by
  refine (leave959 C b d e).trans ?_
  apply card_le_card_of_injOn (fun a => a+b) _ (fun _ _ _ _ h => add_right_cancel h)
  intro x hx
  obtain ⟨m,n⟩ := mem_sdiff.mp hx
  exact mem_filter.mpr ⟨(shift_mem _ _ _).mp m,by simpa using n⟩

lemma common989 (C : Finset G) (d b c : G)
    (miss : (exit989 C d b \ exit989 C d c).card < (fixes C).card) :
    exit989 C d b ⊆ exit989 C d c := by
  intro x hx
  by_contra bad
  have move (t : G) (ht : t ∈ fixes C) (a : G) :
      x+t ∈ exit989 C d a ↔ x ∈ exit989 C d a := by
    simp only [exit989,mem_filter,show x+t-a+d=x-a+d+t by abel,(fixed959 C t).mp ht]
  apply (not_le_of_gt miss)
  refine card_le_card_of_injOn (fun t => x+t) ?_ (fun _ _ _ _ eq => add_left_cancel eq)
  intro t ht
  exact mem_sdiff.mpr ⟨(move t ht _).mpr hx,mt (move t ht _).mp bad⟩

set_option maxHeartbeats 800000 in
theorem reach989 (A B X C : Finset G) (d : G)
    (ac : A ⊆ C) (cx : shift C d ⊆ X)
    (sub : ∀ a ∈ A, ∀ b ∈ B, a-b ∈ X)
    (fill : ∀ x ∈ X, ∃ a ∈ A, ∃ b ∈ B, x=a-b)
    (few : X.card ≤ A.card+3) (lo : 2 ≤ (fixes C).card)
    (shape : (fixes C).card=2 ∧ X.card=C.card ∨ (fixes C).card=3 ∧ X.card=C.card+1)
    (wide : 5 ≤ B.card) : ∀ b ∈ B, shift C b = shift C d := by
  let L := B.filter fun b => shift C b ≠ shift C d
  have off (b : G) (hb : b ∈ L) := (mem_filter.mp hb).2
  have lb : L ⊆ B := filter_subset _ _
  have small : (B \ L).card ≤ (fixes C).card := by
    refine card_le_card_of_injOn (fun b => b-d) ?_ (fun _ _ _ _ e => sub_left_inj.mp e)
    intro b hb
    obtain ⟨h,n⟩ := mem_sdiff.mp hb
    have eq : shift C b = shift C d := by
      by_contra bad
      exact n (mem_filter.mpr ⟨h,bad⟩)
    refine (fixed959 C _).mpr fun x => ?_
    have e : x-d ∈ shift C b ↔ x-d ∈ shift C d := by rw [eq]
    simpa only [shift_mem,sub_add_cancel,show x-d+b=x+(b-d) by abel] using e
  have count := card_sdiff_add_card_eq_card lb
  have cap := card_sdiff_add_card_eq_card cx
  rw [shift_size] at cap
  have r := card_sdiff_add_card_eq_card ac
  let E := exit989 C d
  have part (b : G) (hb : b ∈ B) : (E b ∩ A).card ≤ (X \ shift C d).card := by
    refine card_le_card_of_injOn (fun x => x-b) ?_ (fun _ _ _ _ e => sub_left_inj.mp e)
    intro x hx
    obtain ⟨ex,ax⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨sub _ ax _ hb,mt (shift_mem _ _ _).mp (mem_filter.mp ex).2⟩
  have bound (b : G) (hb : b ∈ B) : (E b).card ≤ 3 := by
    have left := card_le_card (sdiff_subset_sdiff (show E b ⊆ C from filter_subset _ _) (Subset.refl A))
    have p := part b hb
    have := card_sdiff_add_card_inter (E b) A
    omega
  have same (b : G) (hb : b ∈ B) (c : G) (hc : c ∈ L) : E b ⊆ E c := by
    apply common989
    have p := part b hb
    have pc := part c (lb hc)
    have lower : (fixes C).card ≤ (E c).card := sz989 C d c (off c hc)
    have ub : (E b ∪ E c).card ≤ (C \ A).card + ((E b ∩ A).card+(E c ∩ A).card) := by
      refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      intro x hx
      by_cases m : x ∈ A
      · apply mem_union_right
        exact (mem_union.mp hx).elim (fun h => mem_union_left _ (mem_inter.mpr ⟨h,m⟩))
          (fun h => mem_union_right _ (mem_inter.mpr ⟨h,m⟩))
      exact mem_union_left _ (mem_sdiff.mpr ⟨union_subset (filter_subset _ C) (filter_subset _ C) hx,m⟩)
    have s := card_sdiff_add_card_inter (E b) (E c)
    have u := card_union_add_card_inter (E b) (E c)
    change (E b \ E c).card < _
    omega
  intro c hc
  by_contra ne
  have mc : c ∈ L := mem_filter.mpr ⟨hc,ne⟩
  have lower : (fixes C).card ≤ (E c).card := sz989 C d c ne
  have hca : Disjoint (E c) A := by
    refine disjoint_left.mpr fun x hx ax => ?_
    have card : L.card ≤ (X \ shift C d).card := by
      refine card_le_card_of_injOn (fun a => x-a) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
      intro a ha
      exact mem_sdiff.mpr ⟨sub _ ax _ (lb ha),mt (shift_mem _ _ _).mp (mem_filter.mp (same c hc a ha hx)).2⟩
    omega
  have le := card_le_card (show E c ⊆ C \ A from fun _ h => mem_sdiff.mpr
    ⟨(mem_filter.mp h).1,disjoint_left.mp hca h⟩)
  have two : (fixes C).card=2 := by omega
  have eq : shift C d = X := eq_of_subset_of_card_le cx (by rw [shift_size];omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (E c).card by omega)
  obtain ⟨a,ma,b,mb,e⟩ := fill (w-d) (cx (mem_image_of_mem _ (mem_filter.mp hw).1))
  have card : L.card ≤ (E c).card := by
    refine card_le_card_of_injOn (fun y => a-y+d) ?_ (fun _ _ _ _ h => sub_right_inj.mp (add_right_cancel h))
    intro y hy
    apply same b mb c mc
    refine mem_filter.mpr ⟨(shift_mem _ _ _).mp (eq.symm ▸ sub a ma y (lb hy)),?_⟩
    have ew : w=a-b+d := by rw [← e, sub_add_cancel]
    rw [show a-y+d-b+d=w-y+d by rw [ew];abel]
    exact (mem_filter.mp (same c hc y hy hw)).2
  have extra : 2 < (E c).card := by omega
  have bnd := bound c hc
  obtain ⟨t,ht,nt⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset G).card < (fixes C).card by rw [card_singleton]; omega)
  have z : 0 ∈ fixes C := (fixed959 C 0).mpr (by simp)
  have both (x : G) : x+t ∈ E c ↔ x ∈ E c := by
    simp only [E,exit989,mem_filter,show x+t-c+d=x-c+d+t by abel,(fixed959 C t).mp ht]
  have neigh : t+t ∈ fixes C := by
    apply (fixed959 C _).mpr
    intro x
    rw [← add_assoc,(fixed959 _ _).mp ht,(fixed959 _ _).mp ht]
  have tt : t+t=0 := by
    have sub : ({0,t} : Finset G) ⊆ fixes C := by
      intro a ha
      rw [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl <;> assumption
    have eq := eq_of_subset_of_card_le sub (by rw [two,card_pair (Ne.symm (show t ≠ 0 by simpa using nt))])
    rw [← eq,mem_insert,mem_singleton] at neigh
    exact neigh.resolve_right (fun h => nt (mem_singleton.mpr (add_left_cancel (h.trans (add_zero _).symm))))
  have m : ({w,w+t} : Finset G) ⊆ E c := by
    intro a ha
    rw [mem_insert,mem_singleton] at ha
    rcases ha with h|h
    · exact h.symm ▸ hw
    · rw [h,both]; exact hw
  have ctr := card_sdiff_add_card_eq_card m
  have nn : w ≠ w+t := fun h => nt (mem_singleton.mpr (add_left_cancel (h.symm.trans (add_zero _).symm)))
  rw [card_pair nn] at ctr
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (E c \ {w,w+t}).card by omega)
  obtain ⟨my,ny⟩ := mem_sdiff.mp hy
  have y' : y+t ∈ E c \ {w,w+t} := by
    refine mem_sdiff.mpr ⟨(both y).mpr my,?_⟩
    simp only [mem_insert,mem_singleton] at ny ⊢
    rintro (h|h)
    · exact ny (.inr (by rw [← h,add_assoc,tt,add_zero]))
    exact ny (.inl (add_right_cancel h))
  have f := card_le_one.mp (show (E c \ {w,w+t}).card ≤ 1 by omega) _ y' _ hy
  exact nt (mem_singleton.mpr (add_left_cancel (f.trans (add_zero _).symm)))
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem stable990 (A B X : Finset G) (z : 0 ∈ B)
    (sub : ∀ a ∈ A, ∀ b ∈ B, a-b ∈ X) 
    (fill : ∀ x ∈ X, ∃ a ∈ A, ∃ b ∈ B, x=a-b)
    (lo : 13 ≤ A.card) (hi : X.card ≤ 16) (wide : 5 ≤ B.card) :
    ∃ C : Finset G, A ⊆ C ∧ C ⊆ X ∧ ∀ b ∈ B, shift C b = C := by
  obtain ⟨C,D,ac,db,⟨d,hd⟩,size,bound,fix⟩ := grow958 A B X ⟨0,z⟩ sub
  have inside : shift C d ⊆ X := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact bound y hy d hd
  have cx := card_le_card inside
  rw [shift_size] at cx
  have small : shift D d ⊆ fixes C := by
    intro t ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    refine (fixed959 C _).mpr fun x => ?_
    have e : x-d ∈ shift C b ↔ x-d ∈ shift C d := by rw [fix b hb d hd]
    simpa only [shift_mem,sub_add_cancel,show x-d+b=x+(b-d) by abel] using e
  have low := card_le_card small
  rw [shift_size] at low
  have all (b : G) (hb : b ∈ B) : shift C b = shift C d := by
    by_contra ne
    have ub : A.card+(fixes C).card ≤ X.card := by
      have big := leave959 C b d ne
      have subA : shift A b ⊆ shift C b := image_mono (fun x => x-b) ac
      have subX : shift A b ⊆ X := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact sub y hy b hb
      have un := card_le_card (union_subset subX inside)
      have cnt := card_union_add_card_inter (shift A b) (shift C d)
      have le := card_le_card (inter_subset_inter subA (Subset.refl (shift C d)))
      have eq := card_sdiff_add_card_inter (shift C b) (shift C d)
      simp only [shift_size] at cnt eq
      omega
    have dvd := dvd959 C
    have cases : (fixes C).card = 2 ∧ X.card=C.card ∨ (fixes C).card=3 ∧ X.card=C.card+1 := by
      by_cases h : (fixes C).card=3
      · rw [h] at dvd;omega
      omega
    exact ne (reach989 A B X C d ac inside sub fill (by omega) (by omega) cases wide b hb)
  have eq : C = shift C d := by simpa [shift] using all 0 z
  exact ⟨C,ac,eq.symm ▸ inside,fun b hb => (all b hb).trans eq.symm⟩
theorem isolate990 (S O T : Finset G) (lock : tight S O T)
    (ht : 4 ≤ T.card) (busy : (cross S O T).card ≤ 3) (t : G) (mt : t ∈ T)
    (clean : ∀ s ∈ S, s-t ∉ cross S O T)
    (rich : 13 ≤ (privateShifts S O T).card)
    (small : (diffSet S T).card ≤ 16)
    (wide : 5 ≤ (shifts S O T).card) :
    cross S O T = ∅ := by
  have move := clean_shifts mt clean
  have z : 0 ∈ shifts S O T := by simpa using move t mt
  obtain ⟨C,ac,cx,stab⟩ := stable990 (privateShifts S O T) _ _ z
    (fun a ha b hb => private_minus_shifts lock (in_diff.mpr ⟨b,hb,by simpa using ha⟩))
    (by
      intro x hx
      obtain ⟨u,hu,h⟩ := in_diff.mp hx
      have m : x+u-t ∈ diffSet S T := in_diff.mpr ⟨t,mt,by simpa using h⟩
      exact ⟨_,mem_sdiff.mpr ⟨m,fun bad => clean _ h (mem_filter.mpr ⟨m,in_diff.mp bad⟩)⟩,
        _,move u hu,by abel⟩) rich small wide
  have same (u : G) (hu : u ∈ T) (x : G) : x+(u-t) ∈ C ↔ x ∈ C := by
    rw [← shift_mem,stab _ (move u hu)]
  have all : diffSet S T ⊆ C := by
    intro x hx
    obtain ⟨u,hu,h⟩ := in_diff.mp hx
    have mem : x+u-t ∈ diffSet S T := in_diff.mpr ⟨t,mt,by simpa using h⟩
    apply (same u hu x).mp
    rw [← add_sub_assoc]
    exact ac (mem_sdiff.mpr ⟨mem,fun bad => clean _ h (mem_filter.mpr ⟨mem,in_diff.mp bad⟩)⟩)
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx',u,hu,ho⟩ := mem_filter.mp hx
  have bound : T.card ≤ (cross S O T).card := by
    refine card_le_card_of_injOn (fun a => x+u-a) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
    intro a ha
    refine mem_filter.mpr ⟨cx ?_,a,ha,by simpa using ho⟩
    apply (same a ha _).mp
    rw [show x+u-a+(a-t) = x+(u-t) by abel]
    exact (same u hu _).mpr (all hx')
  omega
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def share991 (w z : ℕ) := min 6 (if w+z ≤ 1 then 6*w else if w+z = 2 then 3*w else
  if w+z = 3 then 2*w else (3*w+1)/2)
def charge991 (S O T : Finset G) := ∑ x, share991 (hit T S x).card (hit T O x).card

lemma votes991 (A : Finset I) (w z : I → ℕ) (u : ℕ) (pos : 0 < u)
    (many : u ≤ ∑ i ∈ A, w i) (same : ∀ i ∈ A, w i + z i = u) :
    6 ≤ ∑ i ∈ A, share991 (w i) (z i) := by
  by_contra! h
  let c := if u ≤ 1 then 12 else if u = 2 then 6 else if u=3 then 4 else 3
  have enough : 12 ≤ c*u := by unfold c;split_ifs <;> omega
  have le : c * (∑ i ∈ A, w i) ≤ 2 * ∑ i ∈ A, share991 (w i) (z i) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have lt := lt_of_le_of_lt (single_le_sum (f:=fun i => share991 (w i) (z i))
      (fun _ _ => Nat.zero_le _) hi) h
    unfold share991 at lt ⊢
    rw [same i hi] at lt ⊢
    rw [min_eq_right (by omega)]
    unfold c
    split_ifs <;> omega
  have := enough.trans ((Nat.mul_le_mul_left c many).trans le)
  omega

theorem covered991 (A : Finset I) (R : I → Finset G) (U B T : Finset G)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ B ∪ A.biUnion R)
    (fail : ∀ x, x ∈ diffSet U T) :
    6 * Fintype.card G ≤ 6*(B.card*T.card) + ∑ i ∈ A, charge991 (R i) (U \ R i) T := by
  have atx (x : G) : 6 ≤ 6*(hit T B x).card +
      ∑ i ∈ A, share991 (hit T (R i) x).card (hit T (U \ R i) x).card := by
    by_cases b : 0 < (hit T B x).card
    · omega
    have pos := (positive966 T U x).mpr (fail x)
    refine Nat.le_add_left_of_le (votes991 A _ _ _ pos ?_ ?_)
    · refine le_trans (card_le_card ?_) (card_biUnion_le (s:=A) (t:=fun i => hit T (R i) x))
      intro y hy
      obtain ⟨my,h⟩ := mem_filter.mp hy
      rcases mem_union.mp (cover h) with e|e
      · exact (b (card_pos.mpr ⟨y,mem_filter.mpr ⟨my,e⟩⟩)).elim
      obtain ⟨i,hi,ri⟩ := mem_biUnion.mp e
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨my,ri⟩⟩
    intro i hi
    have eq : hit T (U \ R i) x = hit T U x \ hit T (R i) x := by
      ext y
      simp only [hit,mem_filter,mem_sdiff]
      tauto
    rw [eq,add_comm]
    apply card_sdiff_add_card_eq_card
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,sub i hi (mem_filter.mp hy).2⟩
  have le := sum_le_sum (s:=univ) (fun x _ => atx x)
  have mass : (∑ x, (hit T B x).card) = B.card*T.card := by
    simpa [mul_comm] using (anchor_count T B fun _ => 1).symm
  rw [sum_const,card_univ,smul_eq_mul,mul_comm,sum_add_distrib,← mul_sum,mass,sum_comm] at le
  exact le
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def heavy992 (S O T : Finset G) := (cross S O T).filter fun x => 2 ≤ (hit T O x).card

lemma cost992 (S O T : Finset G) (ht : T.card = 4) (dis : Disjoint S O) :
    charge991 S O T + 3*(cross S O T).card + (heavy992 S O T).card ≤
      5*(diffSet S T).card + S.card*T.card := by
  have b (x : G) :
      share991 (hit T S x).card (hit T O x).card + 3*(if x ∈ cross S O T then 1 else 0) +
        (if x ∈ heavy992 S O T then 1 else 0) ≤
      5*(if x ∈ diffSet S T then 1 else 0)+(hit T S x).card := by
    have pos := positive966 T S x
    unfold share991
    by_cases h : x ∈ cross S O T
    · have h' : x ∈ diffSet S T := (mem_filter.mp h).1
      have m := (positive966 T O x).mpr (in_diff.mpr (mem_filter.mp h).2)
      have sum : (hit T S x).card + (hit T O x).card ≤ 4 := by
        have sep : Disjoint (hit T S x) (hit T O x) :=
          disjoint_left.mpr fun _ a b => disjoint_left.mp dis (mem_filter.mp a).2 (mem_filter.mp b).2
        rw [← card_union_of_disjoint sep,← ht]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have := pos.mpr h'
      simp only [heavy992,mem_filter,h,true_and,if_true,h']
      split_ifs <;> omega
    simp only [heavy992,mem_filter,h,false_and,if_false,← pos]
    split_ifs <;> omega
  have count (V : Finset G) : (∑ x, if x ∈ V then 1 else 0 : ℕ) = V.card := by
    rw [← card_filter]; simp
  have mass : (∑ x, (hit T S x).card) = S.card*T.card := by
    simpa [mul_comm] using (anchor_count T S fun _ => 1).symm
  have le := sum_le_sum (s:=univ) (fun x _ => b x)
  simp only [sum_add_distrib,← mul_sum,count,mass] at le
  exact le

theorem profile992 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (dis : Disjoint S O) (lock : tight S O T) (exp : 84 < charge991 S O T)
    (share : (cross S O T).Nonempty) :
    13 ≤ (privateShifts S O T).card ∧ 2 ≤ (cross S O T).card ∧
    (cross S O T).card ≤ 3 ∧ charge991 S O T ≤ 90 ∧
    ((diffSet S T).card = 16 ∨
      (diffSet S T).card=15 ∧ (cross S O T).card=2 ∧ heavy992 S O T = ∅) ∧
    ((cross S O T).card=3 → ∃ x ∈ cross S O T, (hit T O x).card ≤ 1) := by
  obtain ⟨x,hx⟩ := share
  have two := cross_ge_two dis (by omega : 3 ≤ T.card) lock x hx
  have le : (diffSet S T).card ≤ 16 := by
    refine le_trans card_image_le ?_
    rw [card_product,ht,hs]
  have eq := split964 S O T
  have b := cost992 S O T ht dis
  rw [ht,hs] at b
  refine ⟨by omega, two, by omega, by omega,?_,?_⟩
  · rw [← card_eq_zero]; omega
  intro h
  obtain ⟨y,hy,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (heavy992 S O T).card < (cross S O T).card by omega)
  exact ⟨y,hy,by by_contra! p; exact n (mem_filter.mpr ⟨hy,p⟩)⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def dirt993 (S O T : Finset G) := (S ×ˢ T).filter fun z => z.1-z.2 ∈ cross S O T

omit [Fintype G] in
lemma dirt_count993 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (room : 13 ≤ (privateShifts S O T).card) : (dirt993 S O T).card ≤ 3 := by
  let P := dirt993 S O T
  have up : (privateShifts S O T).card ≤ ((S ×ˢ T) \ P).card := by
    refine le_trans (card_le_card (t:=((S ×ˢ T) \ P).image (fun z => z.1-z.2)) ?_) card_image_le
    intro x hx
    obtain ⟨m,free⟩ := mem_sdiff.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp m
    refine mem_image.mpr ⟨z,mem_sdiff.mpr ⟨hz,?_⟩,rfl⟩
    intro hc
    exact free (in_diff.mpr (mem_filter.mp (mem_filter.mp hc).2).2)
  have count : ((S ×ˢ T) \ P).card + P.card = 16 := by
    rw [card_sdiff_add_card_eq_card (show P ⊆ S ×ˢ T from filter_subset _ _),card_product,ht,hs]
  change P.card ≤ 3
  omega

lemma clean993 (S O T : Finset G) :
    T = clean962 S O T ∪ (dirt993 S O T).image Prod.snd := by
  ext t
  rw [mem_union]
  constructor
  · intro ht
    by_cases h : ∀ s ∈ S, s-t ∉ cross S O T
    · exact .inl (mem_filter.mpr ⟨ht,h⟩)
    push Not at h
    obtain ⟨s,hs,m⟩ := h
    exact .inr (mem_image.mpr ⟨(s,t),mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩,m⟩,rfl⟩)
  rintro (m|m)
  · exact (mem_filter.mp m).1
  obtain ⟨p,hp,rfl⟩ := mem_image.mp m
  exact (mem_product.mp (mem_filter.mp hp).1).2

lemma narrow993 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (dis : Disjoint S O) (lock : tight S O T) (exp : 84 < charge991 S O T)
    (share : (cross S O T).Nonempty) :
    ∃ t ∈ clean962 S O T, shift T t = shifts S O T ∧
      (∀ a ∈ clean962 S O T, shift T a = shift T t) ∧
      ((clean962 S O T).card ≤ 1 →
        Set.InjOn Prod.snd (dirt993 S O T : Set (G × G))) := by
  obtain ⟨priv,_,busy,_,_⟩ := profile992 S O T ht hs dis lock exp share
  have n := dirt_count993 S O T ht hs priv
  have le := card_union_le (clean962 S O T) ((dirt993 S O T).image Prod.snd)
  rw [← clean993] at le
  have i : ((dirt993 S O T).image Prod.snd).card ≤ (dirt993 S O T).card := card_image_le
  obtain ⟨t,mt⟩ := card_pos.mp (show 0 < (clean962 S O T).card by omega)
  have eq (a : G) (ha : a ∈ clean962 S O T) : shift T a = shifts S O T := by
    obtain ⟨m,c⟩ := mem_filter.mp ha
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact clean_shifts m c u hu
    rw [shift_size,ht]
    by_contra! h
    have ub : (diffSet S T).card ≤ 16 := by
      refine le_trans card_image_le ?_
      rw [card_product,ht,hs]
    exact share.ne_empty (isolate990 S O T lock ht.ge busy _ m c priv ub h)
  exact ⟨t,mt,eq _ mt,fun a ma => (eq a ma).trans (eq t mt).symm,
    fun h => card_image_iff.mp (by omega)⟩

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma repeat994 (S T : Finset G)
    (ht : T.card=4) (hs : S.card=4)
    (move : ∀ a ∈ T, ∀ b ∈ T, ∃ d : G, d ≠ 0 ∧ a+d ∈ T ∧ b+d ∈ T) :
    (diffSet S T).card ≠ 15 := by
  intro size
  obtain ⟨x,hx,only⟩ := double976 S T (by rw [ht,hs,size])
  have two : 1 < (S.filter fun s => s-x ∈ T).card := by
    rw [card_filter]
    change 1 < reps976 S T x
    rw [only x hx,if_pos rfl];decide
  obtain ⟨s,ms,y,my,ne⟩ := one_lt_card.mp two
  obtain ⟨a,u⟩ := mem_filter.mp ms
  obtain ⟨b,v⟩ := mem_filter.mp my
  obtain ⟨d,nd,sd,yd⟩ := move _ u _ v
  have more : 1 < reps976 S T (x-d) := by
    unfold reps976
    rw [← card_filter]
    refine one_lt_card.mpr ⟨s,mem_filter.mpr ⟨a,?_⟩,y,mem_filter.mpr ⟨b,?_⟩,ne⟩
    · rwa [show s-(x-d)=s-x+d by abel]
    · rwa [show y-(x-d)=y-x+d by abel]
  have z := only _ ((positive976 _ _ _).mp (by omega : 0 < reps976 S T (x-d)))
  rw [if_neg (show x-d ≠ x from fun h => nd (sub_right_inj.mp (h.trans (sub_zero x).symm)))] at z
  omega

omit [Fintype G] in
lemma missing994 (S O T : Finset G) (a : G) (ha : a ∈ T) (d : G)
    (hd : d ∈ shift T a \ shifts S O T) :
    ∃ s ∈ S, (s,a) ∈ dirt993 S O T ∧ d+a ∈ hit T O (s-a) := by
  obtain ⟨m,h⟩ := mem_sdiff.mp hd
  rw [shift_mem] at m
  have p : ∃ s ∈ S, s+d ∈ O := by
    by_contra! no
    exact h (mem_filter.mpr ⟨in_diff.mpr ⟨a,ha,m⟩,no⟩)
  obtain ⟨s,ms,ho⟩ := p
  refine ⟨s,ms,mem_filter.mpr ⟨mem_product.mpr ⟨ms,ha⟩,?_⟩,mem_filter.mpr ⟨m,?_⟩⟩
  · exact mem_filter.mpr ⟨in_diff.mpr ⟨a,ha,by simpa using ms⟩,d+a,m,
      by rw [show s-a+(d+a)=s+d by abel]; exact ho⟩
  · rw [show d+a+(s-a)=s+d by abel]
    exact ho

omit [Fintype G] in
lemma one994 (S O T : Finset G) (a : G) (ha : a ∈ T)
    (inj : Set.InjOn Prod.snd (dirt993 S O T : Set (G × G)))
    (bound : ∀ s ∈ S, (s,a) ∈ dirt993 S O T → (hit T O (s-a)).card ≤ 1) :
    (shift T a \ shifts S O T).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨s,ms,p,h⟩ := missing994 _ _ _ _ ha _ hx
  obtain ⟨r,_,q,l⟩ := missing994 _ _ _ _ ha _ hy
  have eq : (s,a)=(r,a) := inj p q rfl
  have := (Prod.mk.inj eq).1
  subst r
  exact add_right_cancel (card_le_one.mp (bound _ ms p) _ h _ l)

theorem noNear994 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (dis : Disjoint S O) (lock : tight S O T) (exp : 84 < charge991 S O T)
    (share : (cross S O T).Nonempty) : (diffSet S T).card = 16 := by
  obtain ⟨_,_,_,_,full,_⟩ := profile992 S O T ht hs dis lock exp share
  rcases full with yes|⟨size,_,empty⟩
  · exact yes
  obtain ⟨t,mt,eq,all,inj⟩ := narrow993 S O T ht hs dis lock exp share
  exfalso
  refine repeat994 _ _ ht hs ?_ size
  intro a ma b mb
  by_cases h : 1 < (clean962 S O T).card
  · obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp h
    have move (y : G) (my : y ∈ T) : y+(u-v) ∈ T := by
      have z : y-v ∈ shift T v := mem_image_of_mem _ my
      rw [all _ hv,← all _ hu,shift_mem] at z
      rwa [show y+(u-v)=y-v+u by abel]
    exact ⟨u-v,sub_ne_zero.mpr ne,move _ ma,move _ mb⟩
  have low (w : G) (mw : w ∈ T) : 3 ≤ (shift T w ∩ shifts S O T).card := by
    have q := one994 S O T w mw (inj (by omega)) (by
      intro s _ p
      by_contra! high
      have m : s-w ∈ heavy992 S O T := mem_filter.mpr ⟨(mem_filter.mp p).2,high⟩
      simp [empty] at m)
    have z := card_sdiff_add_card_inter (shift T w) (shifts S O T)
    rw [shift_size,ht] at z
    omega
  let A := shift T a ∩ shifts S O T
  let B := shift T b ∩ shifts S O T
  have za : 3 ≤ A.card := low _ ma
  have zb : 3 ≤ B.card := low _ mb
  have q := card_union_add_card_inter A B
  have u : (A ∪ B).card ≤ 4 := by
    rw [← ht,← shift_size T t,eq]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  obtain ⟨d,hd,nd⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset G).card < (A ∩ B).card by rw [card_singleton];omega)
  obtain ⟨xa,xb⟩ := mem_inter.mp hd
  exact ⟨d,by simpa using nd,by rw [add_comm];exact (shift_mem _ _ _).mp (mem_inter.mp xa).1,
    by rw [add_comm];exact (shift_mem _ _ _).mp (mem_inter.mp xb).1⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma step995 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (dis : Disjoint S O) (lock : tight S O T) (exp : 84 < charge991 S O T)
    (share : (cross S O T).Nonempty) (sm : (fixes T).card ≤ 1) :
    ∃ a ∈ shifts S O T, a ≠ 0 ∧ ∃ y ∈ T, y-a ∉ T ∧ ∀ z ∈ T, z-a ∉ T → z=y := by
  obtain ⟨_,_,busy,_,_,one⟩ := profile992 S O T ht hs dis lock exp share
  obtain ⟨t,mt,eq,_,inj⟩ := narrow993 S O T ht hs dis lock exp share
  have full := noNear994 S O T ht hs dis lock exp share
  have l := (limited962 S O T (by rw [← eq,shift_size]) t mt).trans sm
  have k := card_image_iff.mp
    (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product,ht,hs])
  have d : (dirt993 S O T).card ≤ (cross S O T).card :=
    card_le_card_of_injOn (fun p => p.1-p.2) (fun _ m => (mem_filter.mp m).2)
      (fun _ m _ n h => k (mem_filter.mp m).1 (mem_filter.mp n).1 h)
  have size := card_union_le (clean962 S O T) ((dirt993 S O T).image Prod.snd)
  rw [← clean993] at size
  have ii : ((dirt993 S O T).image Prod.snd).card ≤ (dirt993 S O T).card := card_image_le
  obtain ⟨x,hx,low⟩ := one (by omega)
  obtain ⟨u,hu,mu⟩ := in_diff.mp (mem_filter.mp hx).1
  have dirty : (x+u,u) ∈ dirt993 S O T :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mu,hu⟩,by simpa using hx⟩
  have b := one994 S O T u hu (inj l) (by
    intro s _ h
    have e : (s,u)=(x+u,u) := inj l h dirty rfl
    rwa [(Prod.mk.inj e).1,add_sub_cancel_right])
  have ne : u ≠ t := by
    rintro rfl
    exact (mem_filter.mp mt).2 _ mu (by simpa using hx)
  let a := u-t
  have nz : a ≠ 0 := sub_ne_zero.mpr ne
  have bad (z : G) (mz : z ∈ T) (h : z-a ∉ T) :
      z-u ∈ shift T u \ shifts S O T := by
    rw [← eq,mem_sdiff,shift_mem,shift_mem,sub_add_cancel,show z-u+t=z-a by unfold a;abel]
    exact ⟨mz,h⟩
  have ex : ∃ y ∈ T, y-a ∉ T := by
    by_contra! no
    have sub : T ⊆ shift T (-a) := fun z mz => (shift_mem _ _ _).mpr (by
      rw [← sub_eq_add_neg]; exact no z mz)
    have h : -a ∈ fixes T := mem_filter.mpr ⟨mem_univ _,(eq_of_subset_of_card_le sub
      (by rw [shift_size])).symm⟩
    have e := card_le_one.mp sm _ h 0 ((fixed959 T 0).mpr (by simp))
    exact nz (neg_eq_zero.mp e)
  obtain ⟨y,my,out⟩ := ex
  exact ⟨a,by rw [← eq];exact mem_image_of_mem _ hu,nz,y,my,out,fun z mz hz =>
    sub_left_inj.mp (card_le_one.mp b _ (bad z mz hz) _ (bad y my out))⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma edge996 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (full : (diffSet S T).card = 16) (lock : tight S O T)
    (busy : (cross S O T).card ≤ 3) (a : G) (ha : a ∈ shifts S O T) (nz : a ≠ 0)
    (y : G) (my : y ∈ T) (only : ∀ z ∈ T, z-a ∉ T → z=y) : y+a ∈ T := by
  have k := card_image_iff.mp
    (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product,ht,hs])
  obtain ⟨s,ms,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (cross S O T).card < (shift S y).card by rw [shift_size,hs];omega)
  rw [shift_mem] at ms
  have p : s ∈ privateShifts S O T :=
    mem_sdiff.mpr ⟨in_diff.mpr ⟨y,my,ms⟩,fun h => n
      (mem_filter.mpr ⟨in_diff.mpr ⟨y,my,ms⟩,in_diff.mp h⟩)⟩
  obtain ⟨v,mv,r⟩ := in_diff.mp (private_minus_shifts lock
    (in_diff.mpr ⟨a,ha,by rw [sub_add_cancel]; exact p⟩ : s-a ∈ diffSet _ _))
  by_contra out
  have eq := only v mv (by
    intro w
    have e : (s-a+v,v-a)=(s+y,y) := k (mem_product.mpr ⟨r,w⟩) (mem_product.mpr ⟨ms,my⟩)
      (show s-a+v-(v-a)=s+y-y by abel)
    exact out (by rw [← sub_eq_iff_eq_add.mp (Prod.mk.inj e).2];exact mv))
  subst v
  obtain ⟨t,mt,u⟩ := in_diff.mp (mem_filter.mp ha).1
  have e : (s-a+y,t)=(s+y,a+t) := k (mem_product.mpr ⟨r,mt⟩) (mem_product.mpr ⟨ms,u⟩)
    (show s-a+y-t=s+y-(a+t) by abel)
  exact nz (add_right_cancel (((Prod.mk.inj e).2).symm.trans (zero_add t).symm))

lemma line996 (T : Finset G) (ht : T.card=4) (a y : G) (nz : a ≠ 0)
    (my : y ∈ T) (out : y-a ∉ T) (b : y+a ∈ T)
    (only : ∀ z ∈ T, z-a ∉ T → z=y) :
    T = {y,y+a,y+a+a,y+a+a+a} := by
  have ne : y+a ≠ y := by simpa using nz
  have two : y+a+a ≠ y := fun e => out (by rw [← eq_sub_iff_add_eq.mpr e]; exact b)
  let R := (T.erase y).erase (y+a)
  have size : R.card=2 := by
    unfold R
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,b⟩),card_erase_of_mem my,ht]
  have prev (z) (m : z ∈ R) : z-a ∈ T.erase y := by
    obtain ⟨n,h⟩ := mem_erase.mp m
    obtain ⟨q,v⟩ := mem_erase.mp h
    exact mem_erase.mpr ⟨fun e => n (sub_eq_iff_eq_add.mp e),by_contra fun p => q (only z v p)⟩
  have c : y+a+a ∈ R := by
    by_contra no
    have v := torsion974 R (-a) (by
      intro z m
      rw [← sub_eq_add_neg]
      exact mem_erase.mpr ⟨fun e => no (by rw [← sub_eq_iff_eq_add.mp e];exact m),prev z m⟩)
    rw [size,two_smul,← neg_add,neg_eq_zero] at v
    exact two (by rw [add_assoc,v,add_zero])
  obtain ⟨z,m,w⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y+a+a} : Finset G).card < R.card by rw [size,card_singleton];decide)
  rw [mem_singleton] at w
  have eq : R = {y+a+a,z} := (eq_of_subset_of_card_le
    (insert_subset c (singleton_subset_iff.mpr m)) (by simp [size,Ne.symm w])).symm
  have p : z-a ∈ R := mem_erase.mpr ⟨fun e => w (sub_eq_iff_eq_add.mp e),prev z m⟩
  rw [eq,mem_insert,mem_singleton] at p
  have e := sub_eq_iff_eq_add.mp (p.resolve_right (by simpa using nz))
  rw [e] at eq
  rw [← eq,show insert (y+a) R=T.erase y from insert_erase (mem_erase.mpr ⟨ne,b⟩),insert_erase my]
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def form997 (T : Finset G) : Prop :=
  (∃ y a : G, T = {y,y+a,y+a+a,y+a+a+a}) ∨
  (∃ y a h : G, h+h=0 ∧ T = {y,y+h,y+a,y+a+h})

lemma pair997 (T : Finset G) (ht : T.card=4) (two : (fixes T).card = 2) :
    ∃ y a h : G, h+h=0 ∧ T = {y,y+h,y+a,y+a+h} := by
  obtain ⟨h,mh,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset G).card < (fixes T).card by rw [two,card_singleton];decide)
  rw [mem_singleton] at nz
  have hh := torsion974 (fixes T) h (by
    intro x hx
    rw [fixed959] at hx ⊢
    intro z
    rw [← add_assoc,(fixed959 T h).mp mh,hx])
  rw [two,two_smul] at hh
  obtain ⟨y,my⟩ := card_pos.mp (by omega : 0 < T.card)
  have f := (fixed959 T h).mp mh
  have yn : y ≠ y+h := Ne.symm (by simpa using nz)
  obtain ⟨x,mx,e⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y,y+h} : Finset G).card < T.card by simp [yn,ht])
  simp only [mem_insert,mem_singleton,not_or] at e
  have g : y ≠ x+h := by
    intro eq
    exact e.2 (by rw [eq,add_assoc,hh,add_zero])
  have d : y+h ≠ x+h := fun eq => e.1 (add_right_cancel eq).symm
  have j : x ≠ x+h := Ne.symm (by simpa using nz)
  refine ⟨y,x-y,h,hh,?_⟩
  rw [add_sub_cancel]
  exact (eq_of_subset_of_card_le (by
    simp [my,mx,(f x).mpr mx,(f y).mpr my,insert_subset_iff])
    (by simp [ht,yn,g,d,j,Ne.symm e.1,Ne.symm e.2])).symm

theorem form_of_cost997 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (dis : Disjoint S O) (lock : tight S O T) (exp : 84 < charge991 S O T)
    (share : (cross S O T).Nonempty) : form997 T := by
  obtain ⟨_,_,busy,_⟩ := profile992 S O T ht hs dis lock exp share
  by_cases sm : (fixes T).card ≤ 1
  · obtain ⟨a,ma,nz,y,my,out,only⟩ := step995 S O T ht hs dis lock exp share sm
    have b := edge996 S O T ht hs (noNear994 S O T ht hs dis lock exp share)
      lock busy a ma nz y my only
    exact .inl ⟨y,a,line996 T ht a y nz my out b only⟩
  have l := (shared962 S O T share).trans busy
  have z := dvd959 T
  rw [ht] at z
  exact .inr (pair997 T ht (by
    by_contra no
    rw [show (fixes T).card=3 by omega] at z
    exact absurd z (by decide)))
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def ends998 (S : Finset G) (d h : G) := S.filter fun s => s+d ∉ S ∧ s+d+h ∉ S

lemma twin998 (S T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (full : (diffSet S T).card = 16) (s : G) (ms : s ∈ S)
    (v : G) (mv : v ∈ T) (w : G) (mw : w ∈ T) (ne : w ≠ v) :
    s-v+w ∉ S := by
  intro m
  have k := card_image_iff.mp
    (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product,ht,hs])
  have e : (s-v+w,w)=(s,v) := k (mem_product.mpr ⟨m,mw⟩) (mem_product.mpr ⟨ms,mv⟩)
    (show s-v+w-w=s-v by abel)
  exact ne (Prod.mk.inj e).2

lemma ends_bound998 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (full : (diffSet S T).card = 16) (lock : tight S O T)
    (busy : (cross S O T).card ≤ 3) (t : G) (eq : shift T t = shifts S O T)
    (d h b u v : G) (mu : u ∈ T) (mv : v ∈ T) (ne : u ≠ v)
    (fu : t-u-b ∈ T) (fv : t-v-b ∈ T)
    (out : ∀ s ∈ ends998 S d h, s+b ∉ diffSet S T) :
    (ends998 S d h).card ≤ 1 := by
  let W : Finset G := {u,v}
  have k := card_image_iff.mp
    (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product,ht,hs])
  have sub : ends998 S d h ×ˢ W ⊆ S ×ˢ T :=
    product_subset_product (filter_subset _ _) (by simp [W,insert_subset_iff,mu,mv])
  have z : (ends998 S d h ×ˢ W).card ≤ (cross S O T).card := by
    refine card_le_card_of_injOn (fun p => p.1-p.2) ?_ (fun _ m _ n e => k (sub m) (sub n) e)
    rintro ⟨s,w⟩ m
    obtain ⟨ms,mw⟩ := mem_product.mp m
    have inX : s-w ∈ diffSet S T := mem_image_of_mem (fun p : G × G => p.1-p.2) (sub m)
    refine mem_filter.mpr ⟨inX,?_⟩
    change ∃ x ∈ T, s-w+x ∈ O
    rw [← in_diff]
    by_contra no
    apply out s ms
    apply private_minus_shifts lock
    refine in_diff.mpr ⟨-w-b,?_,?_⟩
    · rw [← eq,shift_mem,show -w-b+t=t-w-b by abel]
      simp only [W,mem_insert,mem_singleton] at mw
      rcases mw with rfl|rfl <;> assumption
    · rw [show s+b+(-w-b)=s-w by abel]
      exact mem_sdiff.mpr ⟨inX,no⟩
  rw [card_product,show W.card=2 by simp [W,ne]] at z
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma edge999 (S T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (full : (diffSet S T).card = 16) (d h a y : G) (my : y ∈ T)
    (edge : ∀ v ∈ T, (v+a ∈ T ∧ v+a ≠ y) ∨ v+a=y+d ∨ v+a=y+d+h) :
    ∀ s ∈ ends998 S d h, s+(a-y) ∉ diffSet S T := by
  intro s ms hit
  obtain ⟨v,mv,r⟩ := in_diff.mp hit
  obtain ⟨m,e,f⟩ := mem_filter.mp ms
  rw [show s+(a-y)+v=s-y+(v+a) by abel] at r
  rcases edge v mv with ⟨l,ne⟩|l|l
  · exact twin998 S T ht hs full s m y my _ l ne r
  · exact e (by rw [l,show s-y+(y+d)=s+d by abel] at r;exact r)
  · exact f (by rw [l,show s-y+(y+d+h)=s+d+h by abel] at r;exact r)

omit [AddCommGroup G] in
lemma distinct999 (y a b c : G) (size : ({y,a,b,c} : Finset G).card=4) :
    a ≠ y ∧ b ≠ y ∧ c ≠ y := by
  have up : ({a,b,c} : Finset G).card ≤ 3 := by
    have := card_insert_le a ({b,c} : Finset G)
    have := card_insert_le b ({c} : Finset G)
    rw [card_singleton] at this
    omega
  have out : y ∉ ({a,b,c} : Finset G) := fun h => by rw [insert_eq_of_mem h] at size;omega
  simp only [mem_insert,mem_singleton,not_or] at out
  exact ⟨Ne.symm out.1,Ne.symm out.2.1,Ne.symm out.2.2⟩

lemma forward999 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (full : (diffSet S T).card = 16) (lock : tight S O T)
    (busy : (cross S O T).card ≤ 3) (t : G) (eq : shift T t = shifts S O T)
    (y a : G) (line : T = {y,y+a,y+a+a,y+a+a+a}) (top : t=y+a+a ∨ t=y+a+a+a) :
    (ends998 S (4 • a) 0).card ≤ 1 := by
  obtain ⟨n,m,k⟩ := distinct999 y (y+a) (y+a+a) (y+a+a+a) (by rwa [← line])
  refine ends_bound998 S O T ht hs full lock busy t eq _ _ (a-y) y (y+a)
    (by simp [line]) (by simp [line]) (Ne.symm n) ?_ ?_ ?_
  · rcases top with rfl|rfl
    · rw [show y+a+a-y-(a-y)=y+a by abel];simp [line]
    · rw [show y+a+a+a-y-(a-y)=y+a+a by abel];simp [line]
  · rcases top with rfl|rfl
    · rw [show y+a+a-(y+a)-(a-y)=y by abel];simp [line]
    · rw [show y+a+a+a-(y+a)-(a-y)=y+a by abel];simp [line]
  apply edge999 S T ht hs full _ _ _ _ (by simp [line])
  intro v mv
  simp only [line,mem_insert,mem_singleton] at mv
  rcases mv with rfl|rfl|rfl|rfl
  · exact .inl ⟨by simp [line],n⟩
  · exact .inl ⟨by simp [line],m⟩
  · exact .inl ⟨by simp [line],k⟩
  · exact .inr (.inl (by abel))
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma double1000 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (full : (diffSet S T).card = 16) (lock : tight S O T)
    (busy : (cross S O T).card ≤ 3) (t : G) (eq : shift T t = shifts S O T)
    (y a h : G) (hh : h+h=0) (line : T = {y,y+h,y+a,y+a+h}) (top : t=y+a ∨ t=y+a+h) :
    (ends998 S (2 • a) h).card ≤ 1 := by
  obtain ⟨n,m,k⟩ := distinct999 y (y+h) (y+a) (y+a+h) (by rwa [← line])
  refine ends_bound998 S O T ht hs full lock busy t eq _ _ (a-y) y (y+h)
    (by simp [line]) (by simp [line]) (Ne.symm n) ?_ ?_ ?_
  · rcases top with rfl|rfl
    · rw [show y+a-y-(a-y)=y by abel];simp [line]
    · rw [show y+a+h-y-(a-y)=y+h by abel];simp [line]
  · rcases top with rfl|rfl
    · rw [show y+a-(y+h)-(a-y)=y+h-(h+h) by abel,hh,sub_zero];simp [line]
    · rw [show y+a+h-(y+h)-(a-y)=y by abel];simp [line]
  apply edge999 S T ht hs full _ _ _ _ (by simp [line])
  intro v mv
  simp only [line,mem_insert,mem_singleton] at mv
  rcases mv with rfl|rfl|rfl|rfl
  · exact .inl ⟨by simp [line],m⟩
  · rw [show y+h+a=y+a+h by abel]; exact .inl ⟨by simp [line],k⟩
  · exact .inr (.inl (by abel))
  · exact .inr (.inr (by abel))

lemma turn1000 (S : Finset G) (d h : G) (hh : h+h=0)
    (sep : ∀ x ∈ S, x+h ∈ S → h=0) :
    (ends998 S d h).card ≤ (ends998 S (-d) h).card := by
  let A := S \ ends998 S (-d) h
  let f := fun x => if x-d ∈ S then x-d else x-d+h
  have move (x) (hx : x ∈ A) : f x ∈ S ∧ (f x+d=x ∨ f x+d+h=x) := by
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    dsimp [f]
    split
    · exact ⟨by assumption,.inl (sub_add_cancel _ _)⟩
    next w =>
      refine ⟨?_,.inr (by rw [show x-d+h+d+h=x+(h+h) by abel,hh,add_zero])⟩
      by_contra no
      exact n (mem_filter.mpr ⟨m,by simpa only [← sub_eq_add_neg] using And.intro w no⟩)
  have le : A.card ≤ (S \ ends998 S d h).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro x hx
      obtain ⟨m,p⟩ := move x hx
      have n := (mem_sdiff.mp hx).1
      refine mem_sdiff.mpr ⟨m,fun b => ?_⟩
      obtain ⟨_,q,r⟩ := mem_filter.mp b
      rcases p with e|e
      · exact q (e.symm ▸ n)
      · exact r (e.symm ▸ n)
    · intro x hx y hy e
      have p := (move _ hx).2
      have q := (move _ hy).2
      rw [e] at p
      have b : f y+d ∈ S → f y+d+h ∈ S → f y+d+h=f y+d := fun m n => by
        rw [sep _ m n,add_zero]
      have l := (mem_sdiff.mp hx).1
      have r := (mem_sdiff.mp hy).1
      rcases p with p|p <;> rcases q with q|q
      · exact p.symm.trans q
      · exact p.symm.trans ((b (by rwa [p]) (by rwa [q])).symm.trans q)
      · exact p.symm.trans ((b (by rwa [q]) (by rwa [p])).trans q)
      · exact p.symm.trans q
  have p := card_sdiff_add_card_eq_card (show ends998 S d h ⊆ S from filter_subset _ _)
  have q : A.card + (ends998 S (-d) h).card = S.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def track1001 (T : Finset G) (y a h : G) (k : ℕ) : Prop :=
  (k=4 ∧ h=0 ∧ T={y,y+a,y+a+a,y+a+a+a}) ∨
  (k=2 ∧ h+h=0 ∧ T={y,y+h,y+a,y+a+h})

omit [Fintype G] in
lemma track_of_form1001 (T : Finset G) (f : form997 T) :
    ∃ y a h k, track1001 T y a h k := by
  rcases f with ⟨y,a,e⟩|⟨y,a,h,q,e⟩
  · exact ⟨y,a,0,4,.inl ⟨rfl,rfl,e⟩⟩
  · exact ⟨y,a,h,2,.inr ⟨rfl,q,e⟩⟩

omit [Fintype G] in
lemma apart1001 (S T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (full : (diffSet S T).card = 16) (y a h : G) (k : ℕ) (tr : track1001 T y a h k) :
    ∀ x ∈ S, x+h ∈ S → h=0 := by
  intro x mx p
  rcases tr with ⟨_,q,_⟩|⟨_,_,line⟩
  · exact q
  by_contra ne
  exact twin998 S T ht hs full x mx y (by simp [line]) (y+h) (by simp [line])
    (by simpa using ne) (by rwa [show x-y+(y+h)=x+h by abel])

theorem atMost1001 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (dis : Disjoint S O) (lock : tight S O T) (exp : 84 < charge991 S O T)
    (share : (cross S O T).Nonempty) (y a h : G) (k : ℕ) (tr : track1001 T y a h k) :
    (ends998 S (k • a) h).card ≤ 1 := by
  obtain ⟨_,_,busy,_⟩ := profile992 S O T ht hs dis lock exp share
  obtain ⟨t,mt,eq,_⟩ := narrow993 S O T ht hs dis lock exp share
  have full := noNear994 S O T ht hs dis lock exp share
  have m := (mem_filter.mp mt).1
  have sep := apart1001 S T ht hs full y a h k tr
  rcases tr with ⟨rfl,rfl,line⟩|⟨rfl,hh,line⟩
  · by_cases top : t=y+a+a ∨ t=y+a+a+a
    · exact forward999 S O T ht hs full lock busy t eq y a line top
    apply (turn1000 S _ 0 (by simp) sep).trans
    rw [← smul_neg]
    apply forward999 S O T ht hs full lock busy t eq (y+a+a+a) (-a)
    · simp only [← sub_eq_add_neg,add_sub_cancel_right,line]
      ext x
      simp only [mem_insert,mem_singleton,or_comm,or_assoc]
    · simp only [← sub_eq_add_neg,add_sub_cancel_right]
      simp only [line,mem_insert,mem_singleton] at m
      rcases m with e|e|q
      · exact .inr e
      · exact .inl e
      · exact (top q).elim
  · by_cases top : t=y+a ∨ t=y+a+h
    · exact double1000 S O T ht hs full lock busy t eq y a h hh line top
    apply (turn1000 S _ h hh sep).trans
    rw [← smul_neg]
    apply double1000 S O T ht hs full lock busy t eq (y+a) (-a) h hh
    · simp only [← sub_eq_add_neg,add_sub_cancel_right,line]
      ext x
      simp only [mem_insert,mem_singleton,or_comm,or_left_comm,or_assoc]
    · simp only [← sub_eq_add_neg,add_sub_cancel_right]
      simp only [line,mem_insert,mem_singleton] at m
      rcases m with e|e|q
      · exact .inl e
      · exact .inr e
      · exact (top q).elim
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
lemma tail1002 (T : Finset G) (y a h : G) (k : ℕ) (tr : track1001 T y a h k) :
    (∀ v ∈ T, v+h ∈ T) ∧ (∀ v ∈ T, v-a ∈ T ∨ v-a+k • a ∈ T) := by
  rcases tr with ⟨rfl,rfl,line⟩|⟨rfl,hh,line⟩
  · refine ⟨by simp,?_⟩
    intro v mv
    simp only [line,mem_insert,mem_singleton] at mv
    rcases mv with rfl|rfl|rfl|rfl
    · exact .inr (by rw [show v-a+4 • a=v+a+a+a by abel];simp [line])
    all_goals left;rw [add_sub_cancel_right];simp [line]
  · constructor
    · intro v mv
      simp only [line,mem_insert,mem_singleton] at mv
      rcases mv with rfl|rfl|rfl|rfl <;> simp [line,add_assoc,hh]
    intro v mv
    simp only [line,mem_insert,mem_singleton] at mv
    rcases mv with rfl|rfl|rfl|rfl
    · exact .inr (by rw [show v-a+2 • a=v+a by abel];simp [line])
    · exact .inr (by rw [show y+h-a+2 • a=y+a+h by abel];simp [line])
    · exact .inl (by rw [add_sub_cancel_right];simp [line])
    · exact .inl (by rw [show y+a+h-a=y+h by abel];simp [line])

lemma closed1002 (U T : Finset G) (y a h : G) (k : ℕ) (tr : track1001 T y a h k)
    (cycle : ∀ s ∈ U, s+k • a ∈ U ∨ s+k • a+h ∈ U) :
    ∀ x ∈ diffSet U T, ∀ v ∈ T, ∀ w ∈ T, x+(v-w) ∈ diffSet U T := by
  let X := diffSet U T
  obtain ⟨per,tail⟩ := tail1002 T y a h k tr
  have move (d : G) (p : ∀ x ∈ X, x+d ∈ X) (x : G) : x+d ∈ X ↔ x ∈ X := by
    have e : X = shift X d := eq_of_subset_of_card_le
      (fun z hz => (shift_mem _ _ _).mpr (p z hz)) (by rw [shift_size])
    exact (fixed959 X d).mp (mem_filter.mpr ⟨mem_univ _,e.symm⟩) x
  have ph := move (-h) (by
    intro x hx
    obtain ⟨v,mv,s⟩ := in_diff.mp hx
    exact in_diff.mpr ⟨v+h,per v mv,by rwa [show x+ -h+(v+h)=x+v by abel]⟩)
  have pa := move a (by
    intro x hx
    obtain ⟨v,mv,s⟩ := in_diff.mp hx
    rcases tail v mv with q|q
    · exact in_diff.mpr ⟨v-a,q,by rwa [show x+a+(v-a)=x+v by abel]⟩
    rcases cycle _ s with e|e
    · exact in_diff.mpr ⟨_,q,by rwa [show x+a+(v-a+k • a)=x+v+k • a by abel]⟩
    exact in_diff.mpr ⟨_,per _ q,by rwa [show x+a+(v-a+k • a+h)=x+v+k • a+h by abel]⟩)
  have all (v) (mv : v ∈ T) (x : G) : x+(v-y) ∈ X ↔ x ∈ X := by
    have p (z) : z+h ∈ X ↔ z ∈ X := by simpa using (ph (z+h)).symm
    rw [show x+(v-y)=x-y+v by abel]
    rcases tr with ⟨_,_,line⟩|⟨_,_,line⟩ <;> simp only [line,mem_insert,mem_singleton] at mv <;>
      rcases mv with rfl|rfl|rfl|rfl <;> simp only [← add_assoc,sub_add_cancel,pa,p]
  intro x hx v mv w mw
  apply (all w mw _).mp
  rw [show x+(v-w)+(w-y)=x+(v-y) by abel]
  exact (all v mv x).mpr hx
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

open scoped Classical in
noncomputable def rank1003 (S : Finset (Fin n)) :=
  if rigid975 S 16 then 0 else if rigid975 S 12 then 1 else if rigid975 S 15 then 2 else 3

lemma cross1003 {G : Type*} [AddCommGroup G] [DecidableEq G] {S O T : Finset G} {x : G} :
    x ∈ cross S O T ↔ x ∈ diffSet S T ∧ ∃ t ∈ T, x+t ∈ O := mem_filter

lemma ban1003 (S O T : Finset (Fin n)) (ht : T.card=4)
    (full : (diffSet S T).card = 16) (busy : (cross S O T).card ≤ 3)
    (share : (cross S O T).Nonempty) (ord : rank1003 S ≤ rank1003 T) :
    ¬rigid975 T 16 := by
  intro t
  have r : rigid975 S 16 := by
    unfold rank1003 at ord
    rw [if_pos t] at ord
    split_ifs at ord <;> first | assumption | omega
  obtain ⟨x,hx⟩ := share
  obtain ⟨m,u,mu,p⟩ := cross1003.mp hx
  have l : T.card ≤ (cross S O T).card := by
    refine card_le_card_of_injOn (fun v => x+u-v) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
    intro v mv
    refine cross1003.mpr ⟨filled975 (diff975 r t) full m ?_,v,mv,by simpa using p⟩
    rw [show x+u-v-x=u-v by abel]
    exact t _ mu _ mv
  omega

lemma lift1003 (T : Finset (Fin n)) (y a h : Fin n) (k : ℕ) (tr : track1001 T y a h k)
    (t : rigid975 T 12) (e : 16 • (k • a) = 0) : rigid975 T 16 := by
  have q : 12 • a = 0 := by
    have m : y+a ∈ T ∧ y ∈ T := by
      rcases tr with ⟨_,_,l⟩|⟨_,_,l⟩ <;> simp [l]
    simpa using t _ m.1 _ m.2
  have v : 64 • a = 0 := by
    rw [← mul_smul] at e
    rcases tr with ⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · exact e
    change 32 • a = 0 at e
    rw [show 64=2*32 by decide,mul_smul,e,smul_zero]
  have z : 16 • a = 0 := by
    rw [show 64=16+4*12 by decide,add_smul,mul_smul,q,smul_zero,add_zero] at v
    exact v
  have w : 16 • h = 0 := by
    have hh : h+h=0 := by
      rcases tr with ⟨_,rfl,_⟩|⟨_,u,_⟩
      · simp
      · exact u
    rw [show 16=8*2 by decide,mul_smul,two_smul,hh,smul_zero]
  have same (x) (mx : x ∈ T) : 16 • x = 16 • y := by
    rcases tr with ⟨_,_,l⟩|⟨_,_,l⟩ <;> simp only [l,mem_insert,mem_singleton] at mx <;>
      rcases mx with rfl|rfl|rfl|rfl <;> simp only [smul_add,z,w,add_zero]
  intro x mx u mu
  rw [smul_sub,same x mx,same u mu,sub_self]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem loose1004 (S O T : Finset (Fin n)) (ht : T.card=4) (hs : S.card=4)
    (dis : Disjoint S O) (lock : tight S O T) (exp : 84 < charge991 S O T)
    (share : (cross S O T).Nonempty) (ord : rank1003 S ≤ rank1003 T)
    (y a h : Fin n) (k : ℕ) (tr : track1001 T y a h k) :
    ∀ U ⊆ S, U.Nonempty → (ends998 U (k • a) h).Nonempty := by
  intro U sub ne
  by_contra no
  have cycle (s) (m : s ∈ U) : s+k • a ∈ U ∨ s+k • a+h ∈ U := by
    by_contra! p
    exact no ⟨s,mem_filter.mpr ⟨m,p⟩⟩
  have full := noNear994 S O T ht hs dis lock exp share
  obtain ⟨_,_,busy,_⟩ := profile992 S O T ht hs dis lock exp share
  have ban := ban1003 S O T ht full busy share ord
  have z : (diffSet U T).card = U.card * 4 := by
    have inj := card_image_iff.mp
      (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product,ht,hs])
    rw [← ht,← card_product]
    have q : U ×ˢ T ⊆ S ×ˢ T := product_subset_product sub (Finset.Subset.refl _)
    apply card_image_of_injOn
    intro x hx b hb e
    exact inj (q hx) (q hb) e
  have t : rigid975 T (U.card * 4) := by
    rw [← z]
    intro x mx v mv
    exact torsion974 _ _ (fun r mr => closed1002 U T y a h k tr cycle r mr x mx v mv)
  have size := card_le_card sub
  have pos := card_pos.mpr ne
  have three : U.card = 3 := by
    by_contra e
    apply ban
    intro x mx v mv
    have p := t x mx v mv
    rcases (by omega : U.card=1 ∨ U.card=2 ∨ U.card=4) with r|r|r
    · change 16 • (x-v)=0
      rw [show 16=4*(U.card*4) by omega,mul_smul,p,smul_zero]
    · rw [show 16=2*(U.card*4) by omega,mul_smul,p,smul_zero]
    · rwa [show 16=U.card*4 by omega]
  rw [three] at t
  change rigid975 T 12 at t
  have r : rigid975 S 16 ∨ rigid975 S 12 := by
    unfold rank1003 at ord
    rw [if_neg ban,if_pos t] at ord
    split_ifs at ord <;> first | exact .inl (by assumption) | exact .inr (by assumption) | omega
  obtain ⟨s,ms⟩ := ne
  rcases r with r|r
  · apply ban
    apply lift1003 T y a h k tr t
    rcases cycle s ms with p|p
    · simpa using r _ (sub p) _ (sub ms)
    have hh : h+h=0 := by
      rcases tr with ⟨_,rfl,_⟩|⟨_,q,_⟩
      · simp
      · exact q
    have wh : 16 • h = 0 := by rw [show 16=8*2 by decide,mul_smul,two_smul,hh,smul_zero]
    have w := r _ (sub p) _ (sub ms)
    rwa [show s+k • a+h-s=k • a+h by abel,smul_add,wh,add_zero] at w
  obtain ⟨x,mx⟩ := card_pos.mp (show 0 < (diffSet S T).card by omega)
  have l : shift (diffSet S T) x ⊆ kernel974 n 12 := by
    intro z mz
    obtain ⟨v,mv,rfl⟩ := mem_image.mp mz
    exact mem_filter.mpr ⟨mem_univ _,diff975 r t v mv x mx⟩
  have q := (card_le_card l).trans (small974 12 (by decide))
  rw [shift_size,full] at q
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def walk1005 (S : Finset G) (d h : G) :=
  ∀ U ⊆ S, U.Nonempty → (ends998 U d h).Nonempty

lemma peel1005 (S : Finset G) (d h : G)
    (sep : ∀ x ∈ S, x+h ∈ S → h=0)
    (walk : walk1005 S d h) (le : (ends998 S d h).card ≤ 1) (x : G) (mx : x ∈ ends998 S d h) :
    walk1005 (S.erase x) d h ∧ (ends998 (S.erase x) d h).card ≤ 1 ∧
    ∀ z ∈ ends998 (S.erase x) d h, ∃ b : Bool, z+d+(if b then h else 0)=x := by
  have step (z) (m : z ∈ ends998 (S.erase x) d h) : z+d=x ∨ z+d+h=x := by
    obtain ⟨v,a,b⟩ := mem_filter.mp m
    obtain ⟨ne,w⟩ := mem_erase.mp v
    by_contra! p
    exact ne (card_le_one.mp le z (mem_filter.mpr ⟨w,
      fun i => a (mem_erase.mpr ⟨p.1,i⟩),fun i => b (mem_erase.mpr ⟨p.2,i⟩)⟩) x mx)
  refine ⟨fun U sub => walk U (sub.trans (erase_subset _ _)),?_,?_⟩
  · have unique (z) (m : z ∈ ends998 (S.erase x) d h)
        (w) (n : w ∈ ends998 (S.erase x) d h) (eq : z+d=x) (e : w+d+h=x) : z=w := by
      have l := (mem_erase.mp (mem_filter.mp m).1).2
      have r := (mem_erase.mp (mem_filter.mp n).1).2
      have g : w+h=z := add_right_cancel (show w+h+d=z+d by rw [add_right_comm,e,eq])
      have u := sep _ r (by rwa [g])
      rw [u,add_zero] at g
      exact g.symm
    apply card_le_one.mpr
    intro z m w n
    rcases step z m with p|p <;> rcases step w n with q|q
    · exact add_right_cancel (p.trans q.symm)
    · exact unique _ m _ n p q
    · exact (unique _ n _ m q p).symm
    · exact add_right_cancel (add_right_cancel (p.trans q.symm))
  · intro z m
    rcases step z m with p|p
    · exact ⟨false,by simpa using p⟩
    · exact ⟨true,p⟩

def path1005 (d h : G) (b : Bool × Bool × Bool) (x : G) : Finset G :=
  let u := x-d-(if b.1 then h else 0)
  let v := u-d-(if b.2.1 then h else 0)
  let w := v-d-(if b.2.2 then h else 0)
  {x,u,v,w}

lemma shape1005 (S : Finset G) (hs : S.card=4) (d h : G)
    (sep : ∀ x ∈ S, x+h ∈ S → h=0)
    (walk : walk1005 S d h) (le : (ends998 S d h).card ≤ 1) :
    ∃ b x, S = path1005 d h b x := by
  have link (u x f : G) (e : u+d+f=x) : x-d-f=u := by rw [← e];abel
  obtain ⟨x,mx⟩ := walk S (Finset.Subset.refl S) (card_pos.mp (by omega))
  have sx := (mem_filter.mp mx).1
  obtain ⟨p,q,r⟩ := peel1005 S d h sep walk le x mx
  let A := S.erase x
  have ha : A.card=3 := by unfold A;rw [card_erase_of_mem sx,hs]
  obtain ⟨u,mu⟩ := p A (Finset.Subset.refl A) (card_pos.mp (by omega))
  have su := (mem_filter.mp mu).1
  have sa : A ⊆ S := erase_subset _ _
  obtain ⟨p',q',r'⟩ := peel1005 A d h (fun _ m n => sep _ (sa m) (sa n)) p q u mu
  let B := A.erase u
  have hb : B.card=2 := by unfold B;rw [card_erase_of_mem su,ha]
  obtain ⟨v,mv⟩ := p' B (Finset.Subset.refl B) (card_pos.mp (by omega))
  have sv := (mem_filter.mp mv).1
  have sb : B ⊆ S := (erase_subset _ _).trans sa
  obtain ⟨p'',_,r''⟩ := peel1005 B d h (fun _ m n => sep _ (sb m) (sb n)) p' q' v mv
  have hc : (B.erase v).card=1 := by rw [card_erase_of_mem sv,hb]
  obtain ⟨w,mw⟩ := p'' _ (Finset.Subset.refl _) (card_pos.mp (by omega))
  have sw := (mem_filter.mp mw).1
  obtain ⟨b,e⟩ := r u mu
  obtain ⟨c,f⟩ := r' v mv
  obtain ⟨i,g⟩ := r'' w mw
  refine ⟨(b,c,i),x,?_⟩
  simp only [path1005,link _ _ _ e,link _ _ _ f,link _ _ _ g]
  have z : {w} = B.erase v := eq_of_subset_of_card_le (singleton_subset_iff.mpr sw)
    (by rw [hc,card_singleton])
  rw [z,insert_erase sv,insert_erase su,insert_erase sx]
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
lemma move1006 (d h : G) (b : Bool × Bool × Bool) (x y : G) :
    ∀ z ∈ path1005 d h b x, z+(y-x) ∈ path1005 d h b y := by
  intro z mz
  simp only [path1005,mem_insert,mem_singleton] at mz ⊢
  rcases mz with e|e|e|e <;> rw [e]
  · left;abel
  · right;left;abel
  · right;right;left;abel
  · right;right;right;abel

def excess1006 (S U T : Finset G) :=
  tight S (U \ S) T ∧ 84 < charge991 S (U \ S) T ∧ (cross S (U \ S) T).Nonempty

omit [Fintype G] in
lemma avoid1006 {S O T : Finset G} {d : G} (p : d ∈ shifts S O T) :
    ∀ x ∈ S, x+d ∉ O := (mem_filter.mp p).2

omit [Fintype G] [AddCommGroup G] in
lemma dis1006 {S U : Finset G} : Disjoint S (U \ S) :=
  disjoint_left.mpr fun _ m h => (mem_sdiff.mp h).2 m

lemma free1006 (S U T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (e : excess1006 S U T) : ∃ d : G, ∀ s ∈ S, s+d ∉ U := by
  obtain ⟨lock,exp,share⟩ := e
  have dis : Disjoint S (U \ S) := dis1006
  have full := noNear994 S _ T ht hs dis lock exp share
  obtain ⟨t,mt,eq,_⟩ := narrow993 S _ T ht hs dis lock exp share
  obtain ⟨v,mv,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({t} : Finset G).card < T.card by rw [ht,card_singleton];decide)
  rw [mem_singleton] at ne
  have p : v-t ∈ shifts S (U \ S) T := by rw [← eq]; exact mem_image_of_mem _ mv
  refine ⟨v-t,fun s ms m => avoid1006 p _ ms (mem_sdiff.mpr ⟨m,?_⟩)⟩
  rw [show s+(v-t)=s-t+v by abel]
  exact twin998 S T ht hs full s ms t (mem_filter.mp mt).1 v mv ne

lemma apart1006 (A B U T : Finset G) (ht : T.card=4) (ha : A.card=4) (hb : B.card=4)
    (ea : excess1006 A U T) (eb : excess1006 B U T)
    (sub : B ⊆ U) (dis : Disjoint A B) (d : G) (eq : ∀ a ∈ A, a+d ∈ B) : False := by
  obtain ⟨v,free⟩ := free1006 B U T ht hb eb
  have pa := (profile992 A _ T ht ha dis1006 ea.1 ea.2.1 ea.2.2).1
  have pb := (profile992 B _ T ht hb dis1006 eb.1 eb.2.1 eb.2.2).1
  let R := B.image (fun x => x+v)
  have f (x) (mx : x ∈ B) : x+v ∈ R := mem_image_of_mem _ mx
  have ca := cover_private ea.1 (d+v) (by
    intro x m h
    rw [← add_assoc] at h
    exact free _ (eq _ m) (mem_sdiff.mp h).1) R (by
      intro x m;rw [← add_assoc];exact f _ (eq _ m))
  have cb := cover_private eb.1 v (fun x m h => free _ m (mem_sdiff.mp h).1) R f
  have sep : Disjoint (privateShifts A (U \ A) T) (privateShifts B (U \ B) T) := by
    refine disjoint_left.mpr fun x m n => (mem_sdiff.mp m).2 ?_
    obtain ⟨t,mt,h⟩ := in_diff.mp (mem_sdiff.mp n).1
    exact in_diff.mpr ⟨t,mt,mem_sdiff.mpr ⟨sub h,fun u => disjoint_left.mp dis u h⟩⟩
  have l := (card_le_card (union_subset ca cb)).trans
    (show (diffSet R T).card ≤ (R ×ˢ T).card from card_image_le)
  rw [card_union_of_disjoint sep,card_product,ht] at l
  have r : R.card ≤ B.card := card_image_le
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem eight1007 (D : Finset I) (R : I → Finset (Fin n)) (U T : Finset (Fin n))
    (ht : T.card=4) (size : ∀ i ∈ D, (R i).card=4)
    (ord : ∀ i ∈ D, rank1003 (R i) ≤ rank1003 T)
    (sub : ∀ i ∈ D, R i ⊆ U) (dis : Set.PairwiseDisjoint (D : Set I) R)
    (cost : ∀ i ∈ D, excess1006 (R i) U T) :
    D.card ≤ 8 := by
  by_cases ne : D.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty];decide
  obtain ⟨j,mj⟩ := ne
  obtain ⟨q,r,z⟩ := cost j mj
  obtain ⟨y,a,h,k,tr⟩ := track_of_form1001 T
    (form_of_cost997 (R j) _ T ht (size j mj) dis1006 q r z)
  have pick (i : I) : ∃ (b : Bool × Bool × Bool) (x : Fin n), i ∈ D →
      R i = path1005 (k • a) h b x := by
    by_cases m : i ∈ D
    · obtain ⟨u,v,w⟩ := cost i m
      have l := size i m
      have full := noNear994 (R i) _ T ht l dis1006 u v w
      obtain ⟨b,x,e⟩ := shape1005 (R i) l (k • a) h
        (apart1001 _ _ ht l full y a h k tr)
        (loose1004 _ _ _ ht l dis1006 u v w (ord i m) y a h k tr)
        (atMost1001 _ _ _ ht l dis1006 u v w y a h k tr)
      exact ⟨b,x,fun _ => e⟩
    exact ⟨(false,false,false),0,fun c => (m c).elim⟩
  choose b x eq using pick
  have bound : D.card ≤ (univ : Finset (Bool × Bool × Bool)).card := by
    refine card_le_card_of_injOn b (fun _ _ => mem_univ _) ?_
    intro u mu v mv p
    by_contra diff
    apply apart1006 _ _ _ _ ht (size _ mu) (size _ mv) (cost _ mu) (cost _ mv)
      (sub _ mv) (dis mu mv diff) (x v-x u)
    rw [eq u mu,eq v mv,p]
    exact move1006 _ _ _ _ _
  exact bound.trans (by decide)
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma isolated1009 (S O T : Finset G) (ht : T.card=4) (hs : S.card=4)
    (lock : tight S O T) (clear : cross S O T = ∅)
    (size : (diffSet S T).card = 15) : rigid975 S 15 := by
  let X := diffSet S T
  have move (t) (mt : t ∈ T) : shift T t ⊆ fixes X := by
    intro d md
    obtain ⟨u,mu,rfl⟩ := mem_image.mp md
    have le : X ⊆ shift X (u-t) := by
      intro x hx
      rw [shift_mem]
      have p : x ∈ privateShifts S O T := by
        refine mem_sdiff.mpr ⟨hx,fun bad => ?_⟩
        have m : x ∈ cross S O T := mem_filter.mpr ⟨hx,in_diff.mp bad⟩
        simp [clear] at m
      have free := clean_shifts (S:=S) (O:=O) mu (by simp [clear]) t mt
      exact private_minus_shifts lock (in_diff.mpr ⟨_,free,by rwa [show x+(u-t)+(t-u) = x by abel]⟩)
    exact mem_filter.mpr ⟨mem_univ _,(eq_of_subset_of_card_le le (by rw [shift_size])).symm⟩
  have large : 5 < (fixes X).card := by
    by_contra! h
    apply repeat994 S T ht hs _ size
    intro a ma b mb
    have l := (card_le_card (union_subset (move _ ma) (move _ mb))).trans h
    have q := card_union_add_card_inter (shift T a) (shift T b)
    rw [shift_size,shift_size,ht] at q
    obtain ⟨d,m,e⟩ := exists_mem_notMem_of_card_lt_card
      (show ({0} : Finset G).card < (shift T a ∩ shift T b).card by rw [card_singleton];omega)
    rw [mem_inter,shift_mem,shift_mem] at m
    exact ⟨d,by simpa using e,by rw [add_comm];exact m.1,by rw [add_comm];exact m.2⟩
  have full : (fixes X).card = 15 := by
    have q := dvd959 X
    change X.card=15 at size
    rw [size] at q
    obtain ⟨k,e⟩ := q
    have one : k ≤ 2 := by
      have := Nat.mul_le_mul_right k large
      omega
    rcases (by omega : k=0 ∨ k=1 ∨ k=2) with rfl|rfl|rfl <;> omega
  intro a ma b mb
  obtain ⟨t,mt⟩ := card_pos.mp (by omega : 0 < T.card)
  have p (s) (m : s ∈ S) : s-t ∈ X := in_diff.mpr ⟨t,mt,by simpa using m⟩
  have eq : fixes X = shift X (b-t) := eq_of_subset_of_card_le (by
    intro d md
    rw [shift_mem,add_comm]
    exact ((fixed959 X d).mp md _).mpr (p b mb)) (by rw [shift_size,full];exact size.le)
  have m : a-b ∈ fixes X := by rw [eq,shift_mem,show a-b+(b-t)=a-t by abel];exact p _ ma
  rw [← size]
  exact torsion974 X _ (fun x mx => ((fixed959 X _).mp m x).mpr mx)
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem plain1012 (S O T : Finset G) : charge991 S O T ≤ 6*(diffSet S T).card := by
  have red (x : G) : share991 (hit T S x).card (hit T O x).card ≤
      6*(if x ∈ diffSet S T then 1 else 0) := by
    have p := positive966 T S x
    unfold share991
    simp only [← p]
    split_ifs <;> omega
  have eq : (∑ x, if x ∈ diffSet S T then 1 else 0 : ℕ) = (diffSet S T).card := by
    rw [← card_filter];simp
  exact (sum_le_sum (s:=univ) (fun x _ => red x)).trans (by rw [← mul_sum,eq])

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem obstruction1012 (A : Finset I) (R : I → Finset (Fin n)) (U B T : Finset (Fin n))
    (ht : T.card=4) (size : ∀ i ∈ A, (R i).card = T.card)
    (ord : ∀ i ∈ A, rank1003 (R i) ≤ rank1003 T)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ B ∪ A.biUnion R)
    (dis : Set.PairwiseDisjoint (A : Set I) R)
    (fail : ∀ x, x ∈ diffSet U T) (locked : ∀ i ∈ A, tight (R i) (U \ R i) T)
    (room : B.card*T.card+(A.card+1)*(T.card*T.card-2) ≤ n) :
    ∃ D ⊆ A, 1 < D.card ∧ (rigid975 T 16 → 5 < D.card) ∧
      ∀ i ∈ D, costly968 (R i) (U \ R i) T := by
  classical
  let D := A.filter fun i => costly968 (R i) (U \ R i) T
  let E := A.filter fun i => excess1006 (R i) U T
  have ea : E ⊆ A := filter_subset _ _
  have small := eight1007 E R U T ht (fun i m => (size i (ea m)).trans ht)
    (fun i m => ord i (ea m)) (fun i m => sub i (ea m))
    (fun i m j p e => dis (ea m) (ea p) e) (fun _ m => (mem_filter.mp m).2)
  have point (i) (hi : i ∈ A) : charge991 (R i) (U \ R i) T ≤ 84 +
      12*(if i ∈ D then 1 else 0) + 6*(if i ∈ E then 1 else 0) := by
    have le : (diffSet (R i) T).card ≤ 16 := by
      refine le_trans card_image_le ?_
      rw [card_product,size i hi,ht]
    have cap := plain1012 (R i) (U \ R i) T
    by_cases h : i ∈ D
    · rw [if_pos h];omega
    by_cases l : 84 < charge991 (R i) (U \ R i) T
    swap
    · omega
    rcases (cross (R i) (U \ R i) T).eq_empty_or_nonempty with e|e
    · exact (h (mem_filter.mpr ⟨hi,e,by rw [ht];omega⟩)).elim
    have m : i ∈ E := mem_filter.mpr ⟨hi,locked _ hi,l,e⟩
    rw [if_pos m]
    have p := (profile992 _ _ _ ht ((size _ hi).trans ht) dis1006 (locked _ hi) l e).2.2.2.1
    omega
  have count (V : Finset I) (p : V ⊆ A) :
      (∑ i ∈ A, if i ∈ V then 1 else 0 : ℕ) = V.card := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr p]
  have da : D ⊆ A := filter_subset _ _
  have sum := (covered991 A R U B T sub cover fail).trans
    (Nat.add_le_add_left (sum_le_sum point) _)
  rw [Fintype.card_fin,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,
    ← mul_sum,count D da,count E ea] at sum
  rw [ht] at room sum
  refine ⟨D,da,by omega,?_,fun _ m => (mem_filter.mp m).2⟩
  intro t
  have z : E = ∅ := by
    by_contra e
    obtain ⟨i,m⟩ := nonempty_iff_ne_empty.mpr e
    obtain ⟨w,l,p⟩ := (mem_filter.mp m).2
    have s := (size _ (ea m)).trans ht
    have full := noNear994 _ _ _ ht s dis1006 w l p
    have busy := (profile992 _ _ _ ht s dis1006 w l p).2.2.1
    exact ban1003 _ _ _ ht full busy p (ord _ (ea m)) t
  rw [z,card_empty] at sum
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem insert1013 (A : Finset I) (R : I → Finset (Fin n)) (U B T : Finset (Fin n))
    (ht : T.card=4) (size : ∀ i ∈ A, (R i).card = T.card)
    (ord : ∀ i ∈ A, rank1003 (R i) ≤ rank1003 T)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ B ∪ A.biUnion R)
    (dis : Set.PairwiseDisjoint (A : Set I) R)
    (fail : ∀ x, x ∈ diffSet U T) (locked : ∀ i ∈ A, tight (R i) (U \ R i) T)
    (room : B.card*T.card+(A.card+1)*(T.card*T.card-2) ≤ n) : False := by
  obtain ⟨D,da,big,more,rows⟩ := obstruction1012 A R U B T ht size ord sub cover dis fail locked room
  let k := T.card
  have info (i : I) (hi : i ∈ D) :
      let q := (diffSet (R i) T).card
      q ≤ k*k ∧ k*k ≤ q+1 ∧ rigid975 T q ∧ rigid975 (R i) q := by
    obtain ⟨clear,lo⟩ := rows i hi
    have le : (diffSet (R i) T).card ≤ k*k := by
      refine le_trans card_image_le ?_
      rw [card_product,size _ (da hi)]
    have t : rigid975 T (diffSet (R i) T).card := isolated974 _ _ _ (locked i (da hi)) clear
    refine ⟨le,lo,t,?_⟩
    change (diffSet (R i) T).card ≤ T.card*T.card at le
    rw [ht] at le lo
    rcases (by omega : (diffSet (R i) T).card=15 ∨ (diffSet (R i) T).card=16) with e|e
    · rw [e]
      exact isolated1009 _ _ _ ht ((size _ (da hi)).trans ht) (locked _ (da hi)) clear e
    rw [e] at t ⊢
    have o := ord _ (da hi)
    unfold rank1003 at o
    rw [if_pos t] at o
    split_ifs at o <;> first | assumption | omega
  obtain ⟨i0,m0⟩ := card_pos.mp (show 0 < D.card by omega)
  let q := (diffSet (R i0) T).card
  obtain ⟨high,low,tt,_⟩ := info i0 m0
  change q ≤ k*k at high
  change k*k ≤ q+1 at low
  change rigid975 T q at tt
  have same (i : I) (hi : i ∈ D) : (diffSet (R i) T).card = q := by
    obtain ⟨u,v,r,_⟩ := info i hi
    rcases lt_trichotomy (diffSet (R i) T).card q with a|a|a
    · exact (opposite978 T (by omega) _ r (by rwa [show (diffSet (R i) T).card + 1 = q by omega])).elim
    · exact a
    exact (opposite978 T (by omega) q tt (by rwa [show q+1 = (diffSet (R i) T).card by omega])).elim
  have rigidity (i : I) (hi : i ∈ D) : rigid975 (R i) q := by
    rw [← same i hi]; exact (info i hi).2.2.2
  have apart (i : I) (hi : i ∈ D) (j : I) (hj : j ∈ D) (ne : i ≠ j) :
      q ≤ (diffSet (R i) (R j)).card := by
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (R j).card by rw [size _ (da hj)];omega)
    obtain ⟨t,mt⟩ := card_pos.mp (show 0 < T.card by omega)
    refine stack975 _ _ T _ _ q (same i hi) (same j hj) (rows i hi).1 (rows j hj).1
      (locked j (da hj)) ?_ ?_ (rigidity i hi) (rigidity j hj) tt r hr t mt
    · intro x hx
      exact mem_sdiff.mpr ⟨sub j (da hj) hx,disjoint_left.mp (dis (da hj) (da hi) ne.symm) hx⟩
    intro x hx
    by_cases h : x ∈ R i
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  by_cases full : q=k*k
  · rw [full] at rigidity apart
    have n4 : k=4 := ht
    have g := more (by rwa [← show q=16 by rw [full,n4]] : rigid975 T 16)
    exact (not_le_of_gt (show k+1 < D.card by omega)) (bound979 D R k ht.ge (fun i hi => size i (da hi)) rigidity apart)
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have a := size i (da hi)
  have b := size j (da hj)
  have e : (R i).card*T.card=q+1 := by rw [a]; change k*k=q+1;omega
  exact (not_lt_of_ge (apart i hi j hj ne)) (near977 _ _ T q (same i hi) (same j hj)
    e (a.trans b.symm) a ht.ge tt (rigidity i hi) (rigidity j hj))
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

noncomputable def order1014 (S : Finset (Fin n)) :=
  if S.card=4 then rank1003 S else rank978 S

lemma move1014 (S : Finset (Fin n)) (d : Fin n) : order1014 (shift S d) = order1014 S := by
  have eq (q : ℕ) : rigid975 (shift S d) q ↔ rigid975 S q := by
    constructor
    · intro h a ma b mb
      simpa only [sub_sub_sub_cancel_right] using h (a-d) (mem_image_of_mem _ ma)
        (b-d) (mem_image_of_mem _ mb)
    intro h a ma b mb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ma
    obtain ⟨y,hy,rfl⟩ := mem_image.mp mb
    rw [sub_sub_sub_cancel_right]
    exact h _ hx _ hy
  simp only [order1014,shift_size,rank981,rank1003]
  split_ifs <;> simp only [eq] at * <;> first | rfl | contradiction

theorem all1014 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (L : Finset (Fin n)) (big : ∀ i ∈ L, 4 ≤ (V i).card) : ∃ w, placed V L w := by
  classical
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with h|ne
    · subst L;exact ⟨fun _ => 0,by simp [placed]⟩
    obtain ⟨m,hm,least⟩ := exists_min_image L (fun i => (V i).card) ne
    obtain ⟨t,mt,top⟩ := exists_max_image (L.filter fun i => (V i).card = (V m).card)
      (fun i => order1014 (V i)) ⟨m,mem_filter.mpr ⟨hm,rfl⟩⟩
    obtain ⟨ht,eq⟩ := mem_filter.mp mt
    let k := (V t).card
    have low : 4 ≤ k := big t ht
    let E := L.erase t
    obtain ⟨w,ok⟩ := ih E (erase_ssubset ht) (fun i hi => big _ (mem_of_mem_erase hi))
    by_contra fail
    have no : ¬∃ g, placed V (insert t E) g := by rwa [show E=L.erase t from rfl,insert_erase ht]
    obtain ⟨miss,locked⟩ := stuck981 V E w ok t no
    let R := fun i => shift (V i) (w i)
    let A := E.filter fun i => (V i).card = k
    let C := E \ A
    have sub : A ⊆ E := filter_subset _ _
    have csub : C ⊆ E := sdiff_subset
    have split : C ∪ A = E := sdiff_union_of_subset sub
    have am (i) (hi : i ∈ A) : (V i).card = k := (mem_filter.mp hi).2
    have cm (i) (hi : i ∈ C) : k < (V i).card := by
      have m := csub hi
      have z := least i (mem_of_mem_erase m)
      have bad : (V i).card ≠ k := fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨m,e⟩)
      unfold k at bad ⊢
      omega
    let B := C.biUnion R
    have ck : B.card = ∑ i ∈ C, (V i).card :=
      used_size V C w fun i hi j hj => ok i (csub hi) j (csub hj)
    have cover : used981 V E w ⊆ B ∪ A.biUnion R := by
      rw [show B = C.biUnion R from rfl,← union_biUnion,split]
      exact Subset.rfl
    have room := budget.2.2.2.2.2.2.2 k (by omega)
    have subcost := (sum_le_sum_of_subset (subset_univ L) :
      ∑ i ∈ L, stage953 k (V i).card ≤ ∑ i, stage953 k (V i).card)
    have max := lt_of_le_of_lt subcost room
    have total : ∑ i ∈ L, stage953 k (V i).card =
        B.card*k+(A.card+1)*(k*k-2) := by
      have part : ∑ i ∈ C, stage953 k (V i).card = B.card*k := by
        rw [ck,sum_mul]
        apply sum_congr rfl
        intro i hi
        have h := cm i hi
        simp [stage953,h.le,ne_of_gt h,mul_comm]
      have same : ∑ i ∈ A, stage953 k (V i).card = A.card*(k*k-2) := by
        rw [sum_congr rfl (fun i hi => show stage953 k (V i).card = k*k-2 by simp [am i hi,stage953])]
        simp
      have e : ∑ i ∈ E, stage953 k (V i).card = B.card*k + A.card*(k*k-2) := by
        rw [← split,sum_union (show Disjoint C A from disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2),part,same]
      rw [← add_sum_erase _ _ ht,show L.erase t=E from rfl,e,
        show stage953 k (V t).card=k*k-2 by simp [stage953,k],Nat.add_mul,one_mul]
      omega
    rw [total] at max
    have sizes (i) (hi : i ∈ A) : (R i).card = (V t).card := by
      rw [show R i=shift (V i) (w i) from rfl,shift_size,am i hi]
    have ord (i) (hi : i ∈ A) : order1014 (R i) ≤ order1014 (V t) := by
      rw [show R i=shift (V i) (w i) from rfl,move1014]
      exact top i (mem_filter.mpr ⟨mem_of_mem_erase (sub hi),(am i hi).trans eq⟩)
    have inside (i) (hi : i ∈ A) : R i ⊆ used981 V E w :=
      fun x hx => mem_biUnion.mpr ⟨i,sub hi,hx⟩
    have sep : Set.PairwiseDisjoint (A : Set (Fin n)) R :=
      fun i hi j hj => ok i (sub hi) j (sub hj)
    by_cases four : (V t).card = 4
    · exact insert1013 A R (used981 V E w) B (V t) four sizes
        (fun i hi => by simpa only [order1014,sizes i hi,if_pos four] using ord i hi)
        inside cover sep miss (fun i hi => locked i (sub hi)) max.le
    exact insert980 A R (used981 V E w) B (V t) (by unfold k at low;omega) sizes
      (fun i hi => by simpa only [order1014,sizes i hi,if_neg four] using ord i hi)
      inside cover sep miss (fun i hi => locked i (sub hi)) max.le

theorem four1014 : layer983 n 4 := by
  intro V _ budget _
  exact all1014 V budget _ fun _ m => (mem_filter.mp m).2
end Gap

namespace Gap
theorem horizontal983 {n : ℕ} [NeZero n] (b : layer983 n 3)
    (c : layer983 n 2) : horizontal955 n := by
  intro V size h
  apply c V size h
  apply b V size h
  exact all1014 V h _ fun i hi => (mem_filter.mp hi).2
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma repeat1019 (S T : Finset G)
    (near : S.card*T.card = (diffSet S T).card + 1)
    (move : ∀ a ∈ T, ∀ b ∈ T, ∃ d : G, d ≠ 0 ∧ a+d ∈ T ∧ b+d ∈ T) :
    False := by
  obtain ⟨x,hx,only⟩ := double976 S T near
  have two : 1 < (S.filter fun s => s-x ∈ T).card := by
    rw [card_filter]
    change 1 < reps976 S T x
    rw [only x hx,if_pos rfl];decide
  obtain ⟨s,ms,y,my,ne⟩ := one_lt_card.mp two
  obtain ⟨a,u⟩ := mem_filter.mp ms
  obtain ⟨b,v⟩ := mem_filter.mp my
  obtain ⟨d,nd,sd,yd⟩ := move _ u _ v
  have more : 1 < reps976 S T (x-d) := by
    unfold reps976
    rw [← card_filter]
    refine one_lt_card.mpr ⟨s,mem_filter.mpr ⟨a,?_⟩,y,mem_filter.mpr ⟨b,?_⟩,ne⟩
    · rwa [show s-(x-d)=s-x+d by abel]
    · rwa [show y-(x-d)=y-x+d by abel]
  have z := only _ ((positive976 _ _ _).mp (by omega : 0 < reps976 S T (x-d)))
  rw [if_neg (show x-d ≠ x from fun h => nd (sub_right_inj.mp (h.trans (sub_zero x).symm)))] at z
  omega

lemma invariant1019 (S O T : Finset G) (lock : tight S O T) (clear : cross S O T = ∅)
    (t : G) (mt : t ∈ T) : shift T t ⊆ fixes (diffSet S T) := by
    let X := diffSet S T
    intro d md
    obtain ⟨u,mu,rfl⟩ := mem_image.mp md
    have le : X ⊆ shift X (u-t) := by
      intro x hx
      rw [shift_mem]
      have p : x ∈ privateShifts S O T := by
        refine mem_sdiff.mpr ⟨hx,fun bad => ?_⟩
        have m : x ∈ cross S O T := mem_filter.mpr ⟨hx,in_diff.mp bad⟩
        simp [clear] at m
      have free := clean_shifts (S:=S) (O:=O) mu (by simp [clear]) t mt
      exact private_minus_shifts lock (in_diff.mpr ⟨_,free,by rwa [show x+(u-t)+(t-u) = x by abel]⟩)
    exact mem_filter.mpr ⟨mem_univ _,(eq_of_subset_of_card_le le (by rw [shift_size])).symm⟩

lemma near1019 (S O T : Finset G)
    (lock : tight S O T) (clear : cross S O T = ∅)
    (near : S.card*T.card = (diffSet S T).card + 1)
    (bound : (diffSet S T).card = 8 ∨ (diffSet S T).card = 11)
    (ht : T.card=3) : rigid975 S (diffSet S T).card := by
  let X := diffSet S T
  have move := invariant1019 S O T lock clear
  have large : 4 < (fixes X).card := by
    by_contra! h
    apply repeat1019 S T near
    intro a ma b mb
    have l := (card_le_card (union_subset (move _ ma) (move _ mb))).trans h
    have q := card_union_add_card_inter (shift T a) (shift T b)
    rw [shift_size,shift_size,ht] at q
    obtain ⟨d,m,e⟩ := exists_mem_notMem_of_card_lt_card
      (show ({0} : Finset G).card < (shift T a ∩ shift T b).card by rw [card_singleton];omega)
    rw [mem_inter,shift_mem,shift_mem] at m
    exact ⟨d,by simpa using e,by rw [add_comm];exact m.1,by rw [add_comm];exact m.2⟩
  have full : (fixes X).card = X.card := by
    obtain ⟨k,e⟩ := dvd959 X
    change X.card = 8 ∨ X.card = 11 at bound
    have one : k ≤ 2 := by
      have := Nat.mul_le_mul_right k large
      omega
    rcases (by omega : k=0 ∨ k=1 ∨ k=2) with rfl|rfl|rfl <;> omega
  intro a ma b mb
  obtain ⟨t,mt⟩ := card_pos.mp (by omega : 0 < T.card)
  have p (s) (m : s ∈ S) : s-t ∈ X := in_diff.mpr ⟨t,mt,by simpa using m⟩
  have eq : fixes X = shift X (b-t) := eq_of_subset_of_card_le (by
    intro d md
    rw [shift_mem,add_comm]
    exact ((fixed959 X d).mp md _).mpr (p b mb)) (by rw [shift_size,full])
  have m : a-b ∈ fixes X := by rw [eq,shift_mem,show a-b+(b-t)=a-t by abel];exact p _ ma
  exact torsion974 X _ (fun x mx => ((fixed959 X _).mp m x).mpr mx)
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
lemma exchange1020 (A B U T : Finset G)
    (ea : tight A (U \ A) T) (eb : tight B (U \ B) T)
    (sub : B ⊆ U) (dis : Disjoint A B) (d : G) (eq : ∀ a ∈ A, a+d ∈ B)
    (v : G) (free : ∀ s ∈ B, s+v ∉ U) :
    (privateShifts A (U \ A) T).card + (privateShifts B (U \ B) T).card ≤ B.card*T.card := by
  let R := B.image (fun x => x+v)
  have f (x) (mx : x ∈ B) : x+v ∈ R := mem_image_of_mem _ mx
  have ca := cover_private ea (d+v) (by
    intro x m h
    rw [← add_assoc] at h
    exact free _ (eq _ m) (mem_sdiff.mp h).1) R (by
      intro x m;rw [← add_assoc];exact f _ (eq _ m))
  have cb := cover_private eb v (fun x m h => free _ m (mem_sdiff.mp h).1) R f
  have sep : Disjoint (privateShifts A (U \ A) T) (privateShifts B (U \ B) T) := by
    refine disjoint_left.mpr fun x m n => (mem_sdiff.mp m).2 ?_
    obtain ⟨t,mt,h⟩ := in_diff.mp (mem_sdiff.mp n).1
    exact in_diff.mpr ⟨t,mt,mem_sdiff.mpr ⟨sub h,fun u => disjoint_left.mp dis u h⟩⟩
  have l := (card_le_card (union_subset ca cb)).trans
    (show (diffSet R T).card ≤ (R ×ˢ T).card from card_image_le)
  rw [card_union_of_disjoint sep,card_product] at l
  exact l.trans (Nat.mul_le_mul_right _ card_image_le)

omit [Fintype G] in
lemma all1020 {S O T : Finset G} (clear : cross S O T = ∅) :
    privateShifts S O T = diffSet S T := by
  apply Finset.Subset.antisymm sdiff_subset
  intro x hx
  refine mem_sdiff.mpr ⟨hx,fun b => ?_⟩
  have m : x ∈ cross S O T := cross1003.mpr ⟨hx,in_diff.mp b⟩
  simp [clear] at m

lemma vacant1020 (S U T : Finset G) (ht : T.card=3)
    (near : S.card*T.card = (diffSet S T).card + 1)
    (clear : cross S (U \ S) T = ∅) :
    ∃ d : G, ∀ s ∈ S, s+d ∉ U := by
  obtain ⟨x,hx,only⟩ := double976 S T near
  have count : (T.filter fun t => x+t ∈ S).card ≤ 2 := by
    have le : (T.filter fun t => x+t ∈ S).card ≤ (S.filter fun s => s-x ∈ T).card := by
      refine card_le_card_of_injOn (fun t => x+t) ?_ (fun _ _ _ _ h => add_left_cancel h)
      intro t m
      exact mem_filter.mpr ⟨(mem_filter.mp m).2,by simpa using (mem_filter.mp m).1⟩
    rw [card_filter (p:=fun s => s-x ∈ T)] at le
    change _ ≤ reps976 S T x at le
    rw [only x hx,if_pos rfl] at le
    exact le
  obtain ⟨t,mt,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (T.filter fun t => x+t ∈ S).card < T.card by omega)
  obtain ⟨u,mu,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({t} : Finset G).card < T.card by rw [ht,card_singleton];decide)
  rw [mem_singleton] at ne
  refine ⟨u-t,fun s ms bad => ?_⟩
  have m : s-t ∈ diffSet S T := in_diff.mpr ⟨t,mt,by simpa using ms⟩
  have z : s-t ≠ x := fun e => out (mem_filter.mpr ⟨mt,by rwa [← e,sub_add_cancel]⟩)
  rw [show s+(u-t)=s-t+u by abel] at bad
  have hit : s-t+u ∈ S := by
    by_contra no
    exact clear975 clear m mu (mem_sdiff.mpr ⟨bad,no⟩)
  have two : 1 < (S.filter fun r => r-(s-t) ∈ T).card := by
    refine one_lt_card.mpr ⟨s-t+u,mem_filter.mpr ⟨hit,by simpa using mu⟩,
      s,mem_filter.mpr ⟨ms,by simpa using mt⟩,fun e => ne ?_⟩
    exact add_left_cancel (e.trans (sub_add_cancel s t).symm)
  rw [card_filter] at two
  change 1 < reps976 S T (s-t) at two
  rw [only _ m,if_neg z] at two
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem aligned1021 (S R T : Finset (Fin n)) (q : ℕ)
    (xs : (diffSet S T).card = q) (xr : (diffSet R T).card = q)
    (one : S.card*T.card = q+1) (same : S.card=R.card)
    (c : rigid975 T q) (m : rigid975 S q) (p : rigid975 R q) :
    ∃ d, ∀ s ∈ S, s+d ∈ R := by
  obtain ⟨a,ma,da⟩ := double976 S T (by omega)
  obtain ⟨b,mb,db⟩ := double976 R T (by rw [← same,xr,one])
  have move (s : Fin n) (hs : s ∈ S) : s+b-a ∈ R := by
    let x := s+b
    have left (u : Fin n) (hu : u ∈ S) :
        reps976 R T (x-u) = 1 + if u=s then 1 else 0 := by
      have mi : x-u ∈ diffSet R T := filled975 (diff975 p c) xr mb (by
        rw [show x-u-b=s-u by unfold x; abel]; exact m _ hs _ hu)
      simp only [db _ mi,show x-u=b ↔ u=s by rw [sub_eq_iff_eq_add];simp [x,add_comm,eq_comm]]
    have right (v : Fin n) (hv : v ∈ R) :
        reps976 S T (x-v) = 1 + if v=x-a then 1 else 0 := by
      obtain ⟨u,mu,h⟩ := in_diff.mp mb
      have m0 : s-u ∈ diffSet S T := in_diff.mpr ⟨u,mu,by simpa using hs⟩
      have mi : x-v ∈ diffSet S T := filled975 (diff975 m c) xs m0 (by
        rw [show x-v-(s-u)=b+u-v by unfold x; abel]; exact p _ h _ hv)
      simp only [da _ mi,show x-v=a ↔ v=x-a by rw [eq_sub_iff_add_eq,sub_eq_iff_eq_add];simp [add_comm,eq_comm]]
    have count : (∑ u ∈ S, reps976 R T (x-u)) = ∑ v ∈ R, reps976 S T (x-v) := by
      unfold reps976
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [show v-(x-u)=u-(x-v) by abel]
    rw [sum_congr rfl left,sum_congr rfl right] at count
    by_contra fail
    change x-a ∉ R at fail
    simp [sum_add_distrib,hs,fail,same] at count
  exact ⟨b-a,fun s m => by rw [← add_sub_assoc];exact move s m⟩

theorem single1021 (S R T U : Finset (Fin n)) (ht : T.card = 3)
    (hs : S.card=3 ∨ S.card=4) (same : S.card=R.card)
    (left : tight S (U \ S) T) (right : tight R (U \ R) T)
    (sub : R ⊆ U) (dis : Disjoint S R)
    (c : cross S (U \ S) T=∅) (b : cross R (U \ R) T=∅)
    (xs : S.card*T.card = (diffSet S T).card + 1)
    (xr : R.card*T.card = (diffSet R T).card + 1) : False := by
  have eq : (diffSet R T).card = (diffSet S T).card := by rw [same] at xs;omega
  have bound : (diffSet S T).card = 8 ∨ (diffSet S T).card = 11 := by rw [ht] at xs;omega
  have m := near1019 S _ T left c xs bound ht
  have p := near1019 R _ T right b xr (by rwa [eq]) ht
  rw [eq] at p
  have t : rigid975 T (diffSet S T).card := isolated974 S _ T left c
  obtain ⟨d,h⟩ := aligned1021 S R T _ rfl eq xs same t m p
  obtain ⟨v,f⟩ := vacant1020 R U T ht xr b
  have l := exchange1020 S R U T left right sub dis d h v f
  rw [all1020 c,all1020 b] at l
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] [AddCommGroup G] in
lemma third1022 (T : Finset G) (ht : T.card=3) (t u : G) (mt : t ∈ T) (mu : u ∈ T)
    (ne : u ≠ t) : ∃ v, T = {t,u,v} ∧ v ≠ t ∧ v ≠ u := by
  have m := mem_erase.mpr (And.intro ne mu)
  have e : ((T.erase t).erase u).card = 1 := by rw [card_erase_of_mem m,card_erase_of_mem mt,ht]
  obtain ⟨v,q⟩ := card_eq_one.mp e
  have w : v ∈ (T.erase t).erase u := by simp [q]
  refine ⟨v,?_,(mem_erase.mp (mem_erase.mp w).2).1,(mem_erase.mp w).1⟩
  rw [← q,insert_erase m,insert_erase mt]

omit [Fintype G] in
lemma separate1022 (S T : Finset G) (full : (diffSet S T).card = S.card*T.card)
    (x : G) (u : G) (mu : u ∈ T) (v : G) (mv : v ∈ T) (a : x+u ∈ S) (b : x+v ∈ S) :
    u = v := by
  have k := card_image_iff.mp
    (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product])
  have e : (x+u,u)=(x+v,v) := k (mem_product.mpr ⟨a,mu⟩) (mem_product.mpr ⟨b,mv⟩)
    (show x+u-u=x+v-v by abel)
  exact (Prod.mk.inj e).2

def mark1022 (S : Finset G) (x : G) := if x ∈ S then 1 else 0

omit [Fintype G] in
lemma tile1022 (S T : Finset G) (full : (diffSet S T).card = S.card*T.card)
    (t u v : G) (line : T = {t,u,v}) (ne : u ≠ t) (p : v ≠ t) (q : v ≠ u)
    (x : G) (m : x ∈ diffSet S T) :
    mark1022 S (x+t)+mark1022 S (x+u)+mark1022 S (x+v)=1 := by
  have mt : t ∈ T := by simp [line]
  have mu : u ∈ T := by simp [line]
  have mv : v ∈ T := by simp [line]
  have one := separate1022 S T full x
  have a (h : x+u ∈ S) (l : x+t ∈ S) := ne (one _ mu _ mt h l)
  have b (h : x+v ∈ S) (l : x+t ∈ S) := p (one _ mv _ mt h l)
  have c (h : x+v ∈ S) (l : x+u ∈ S) := q (one _ mv _ mu h l)
  have d : x+t ∈ S ∨ x+u ∈ S ∨ x+v ∈ S := by
    obtain ⟨y,my,h⟩ := in_diff.mp m
    simp only [line,mem_insert,mem_singleton] at my
    rcases my with rfl|rfl|rfl <;> first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)
  unfold mark1022
  by_cases z : x+t ∈ S
  · rw [if_pos z,if_neg (fun h => a h z),if_neg (fun h => b h z)]
  rw [if_neg z]
  by_cases w : x+u ∈ S
  · rw [if_pos w,if_neg (fun h => c h w)]
  rw [if_neg w,if_pos ((d.resolve_left z).resolve_left w)]
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma period1023 (S O T : Finset G) (ht : T.card=3) (lock : tight S O T)
    (clear : cross S O T=∅) (full : (diffSet S T).card=S.card*T.card)
    (u : G) (mu : u ∈ T) (t : G) (mt : t ∈ T) :
    3 • (u-t) ∈ fixes S := by
  by_cases ne : u=t
  · rw [ne,sub_self,smul_zero,fixed959]
    simp
  obtain ⟨v,line,p,q⟩ := third1022 T ht t u mt mu ne
  have mv : v ∈ T := by simp [line]
  let a := u-t
  let b := v-t
  let X := diffSet S T
  have go (y : G) (m : y-t ∈ X) (w : G) (mw : w ∈ T) : y+(w-t)-t ∈ X := by
    have d := invariant1019 S O T lock clear t mt (mem_image_of_mem (fun z => z-t) mw)
    rw [show y+(w-t)-t=y-t+(w-t) by abel]
    exact ((fixed959 X _).mp d _).mpr m
  have step (x : G) (m : x-t ∈ X) :
      mark1022 S x + mark1022 S (x+a) + mark1022 S (x+b)=1 := by
    have f := tile1022 S T full t u v line ne p q (x-t) m
    rwa [sub_add_cancel,show x-t+u=x+a by unfold a;abel,
      show x-t+v=x+b by unfold b;abel] at f
  have sub : S ⊆ shift S (3 • (u-t)) := by
    intro x hx
    have m : x-t ∈ X := in_diff.mpr ⟨t,mt,by simpa using hx⟩
    have ha := go _ m _ mu
    have hb := go _ m _ mv
    have h0 := step x m
    have h1 := step (x+a) ha
    have h2 := step (x+b) hb
    have h3 := step (x+a+a) (go _ ha _ mu)
    have h4 := step (x+a+b) (go _ ha _ mv)
    have h5 := step (x+b+b) (go _ hb _ mv)
    rw [show x+b+a=x+a+b by abel] at h2
    rw [show x+a+b+a=x+a+a+b by abel] at h4
    rw [show x+b+b+a=x+a+b+b by abel] at h5
    have e : mark1022 S x = 1 := if_pos hx
    have r : mark1022 S (x+a+a+a)=1 := by omega
    rw [shift_mem,show x+3 • (u-t)=x+a+a+a by unfold a;abel]
    by_contra no
    simp [mark1022,no] at r
  exact mem_filter.mpr ⟨mem_univ _,(eq_of_subset_of_card_le sub (by rw [shift_size])).symm⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def polar1024 (T : Finset G) := ∃ u ∈ T, ∃ t ∈ T, u ≠ t ∧ 2 • (u-t)=0
def late1024 (T : Finset G) := ¬rigid975 T 6 ∨ polar1024 T

lemma spread1024 (S O T : Finset G) (ht : T.card=3) (lo : 3 ≤ S.card) (hi : S.card ≤ 5)
    (late : late1024 T) (lock : tight S O T) (clear : cross S O T=∅)
    (full : (diffSet S T).card=S.card*T.card) :
    ¬rigid975 T 6 ∧ rigid975 S S.card := by
  have move := period1023 S O T ht lock clear full
  have big : ¬rigid975 T 6 := by
    rcases late with p|⟨u,mu,t,mt,ne,h⟩
    · exact p
    have d := move u mu t mt
    rw [show (3:ℕ)=2+1 by decide,succ_nsmul,h,zero_add] at d
    obtain ⟨x,m⟩ := card_pos.mp (by omega : 0 < S.card)
    have w := ((fixed959 S _).mp d x).mpr m
    apply False.elim
    apply ne
    apply separate1022 S T full (x-t) u mu t mt
    · rwa [show x-t+u=x+(u-t) by abel]
    · simpa using m
  refine ⟨big,?_⟩
  have kills (d : G) (md : d ∈ fixes S) : (fixes S).card • d = 0 := by
    apply torsion974
    intro x hx
    rw [fixed959] at hx ⊢
    intro z
    rw [← add_assoc,(fixed959 S d).mp md,hx]
  have e : (fixes S).card = S.card := by
    have high : 2 < (fixes S).card := by
      by_contra! h
      have z : 0 ∈ fixes S := (fixed959 S 0).mpr (by simp)
      have p := card_pos.mpr (show (fixes S).Nonempty from ⟨0,z⟩)
      apply big
      intro u mu t mt
      have q := kills _ (move u mu t mt)
      rw [← mul_smul] at q
      rcases (by omega : (fixes S).card=1 ∨ (fixes S).card=2) with r|r
      · rw [r] at q
        rw [show 6=2*(1*3) by decide,mul_smul,q,smul_zero]
      rw [r] at q
      exact q
    obtain ⟨k,g⟩ := dvd959 S
    have := Nat.mul_le_mul_right k high
    rcases (by omega : k=0 ∨ k=1) with rfl|rfl <;> omega
  intro u mu t mt
  have eq : fixes S = shift S t := eq_of_subset_of_card_le (by
    intro d md
    rw [shift_mem,add_comm]
    exact ((fixed959 S _).mp md _).mpr mt) (by rw [shift_size,e])
  rw [← e]
  exact kills _ (by rw [eq,shift_mem,sub_add_cancel];exact mu)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma gcd1025 (T : Finset (Fin n)) (a b : ℕ) (u : rigid975 T a) (v : rigid975 T b) :
    rigid975 T (Nat.gcd a b) := by
  intro x mx y my
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (u x mx y my))
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (v x mx y my)))

lemma small1025 (S T : Finset (Fin n)) (ht : T.card=3)
    (near : S.card*T.card = (diffSet S T).card + 1)
    (k : ℕ) (lo : 0 < k) (hi : k ≤ 4) (t : rigid975 T k) : False := by
  have move (v) (mv : v ∈ T) : shift T v ⊆ kernel974 n k := by
    intro x hx
    obtain ⟨u,mu,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,t u mu v mv⟩
  apply repeat1019 S T near
  intro a ma b mb
  have l := (card_le_card (union_subset (move _ ma) (move _ mb))).trans (small974 k lo)
  have q := card_union_add_card_inter (shift T a) (shift T b)
  rw [shift_size,shift_size,ht] at q
  obtain ⟨d,m,e⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset (Fin n)).card < (shift T a ∩ shift T b).card by rw [card_singleton];omega)
  rw [mem_inter,shift_mem,shift_mem] at m
  exact ⟨d,by simpa using e,by rw [add_comm];exact m.1,by rw [add_comm];exact m.2⟩

lemma free1025 (S U T : Finset (Fin n)) (ht : T.card=3)
    (clear : cross S (U \ S) T=∅) (full : (diffSet S T).card=S.card*T.card) :
    ∃ d : Fin n, ∀ s ∈ S, s+d ∉ U := by
  obtain ⟨u,mu,t,mt,ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  refine ⟨u-t,fun s m bad => ?_⟩
  rw [show s+(u-t)=s-t+u by abel] at bad
  have p : s-t ∈ diffSet S T := in_diff.mpr ⟨t,mt,by simpa using m⟩
  exact clear975 clear p mu (mem_sdiff.mpr ⟨bad,
    fun h => ne (separate1022 S T full (s-t) u mu t mt h (by simpa using m))⟩)

lemma full1025 (S R T U : Finset (Fin n)) (ht : T.card=3) (late : late1024 T)
    (lo : 3 ≤ S.card) (hi : S.card ≤ 5) (same : S.card=R.card)
    (left : tight S (U \ S) T) (right : tight R (U \ R) T)
    (sub : R ⊆ U) (dis : Disjoint S R)
    (c : cross S (U \ S) T=∅) (b : cross R (U \ R) T=∅)
    (xs : (diffSet S T).card=S.card*T.card)
    (xr : (diffSet R T).card=R.card*T.card) : False := by
  have a := (spread1024 S _ T ht lo hi late left c xs).2
  have p := (spread1024 R _ T ht (by omega) (by omega) late right b xr).2
  obtain ⟨x,m⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨y,h⟩ := card_pos.mp (by omega : 0 < R.card)
  have move (s) (ms : s ∈ S) : s+(y-x) ∈ R := by
    apply filled975 p rfl h
    rw [show s+(y-x)-y=s-x by abel,← same]
    exact a s ms x m
  obtain ⟨v,f⟩ := free1025 R U T ht b xr
  have e := exchange1020 S R U T left right sub dis _ move v f
  rw [all1020 c,all1020 b,xs,xr,ht] at e
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def cases1026 (q : ℕ) := q=8 ∨ q=9 ∨ q=11 ∨ q=12 ∨ q=15

lemma diff1026 (q r : ℕ) (a : cases1026 q) (b : cases1026 r) (ne : q ≠ r) :
    (Nat.gcd q r ≤ 4) ∧ (q=9 ∨ q=12 ∨ q=15 → r=9 ∨ r=12 ∨ r=15 → Nat.gcd q r ∣ 6) := by
  rcases a with rfl|rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl|rfl <;>
    first | contradiction | decide

def high1026 (S U T : Finset (Fin n)) :=
  tight S (U \ S) T ∧ cross S (U \ S) T=∅ ∧ 3 ≤ S.card ∧ S.card ≤ 5 ∧
  ((diffSet S T).card=S.card*T.card ∨
    S.card ≤ 4 ∧ S.card*T.card=(diffSet S T).card+1)

lemma cases_of1026 (S U T : Finset (Fin n)) (ht : T.card=3) (a : high1026 S U T) :
    cases1026 (diffSet S T).card := by
  obtain ⟨_,_,l,h,e⟩ := a
  rw [ht] at e
  unfold cases1026
  omega

theorem single1026 (S R T U : Finset (Fin n)) (ht : T.card=3) (late : late1024 T)
    (a : high1026 S U T) (b : high1026 R U T)
    (sub : R ⊆ U) (dis : Disjoint S R) : False := by
  have p := cases_of1026 _ _ _ ht a
  have q := cases_of1026 _ _ _ ht b
  obtain ⟨left,c,lo,hi,xs⟩ := a
  obtain ⟨right,e,lr,hr,xr⟩ := b
  have eq : (diffSet S T).card=(diffSet R T).card := by
    by_contra ne
    obtain ⟨l,d⟩ := diff1026 _ _ p q ne
    have old : rigid975 T (diffSet S T).card := isolated974 S _ T left c
    have new : rigid975 T (diffSet R T).card := isolated974 R _ T right e
    have g := gcd1025 T _ _ old new
    have pos := Nat.gcd_pos_of_pos_left (diffSet R T).card
      (show 0 < (diffSet S T).card by unfold cases1026 at p;omega)
    rcases xs with xs|⟨_,xs⟩
    swap
    · exact small1025 S T ht xs _ pos l g
    rcases xr with xr|⟨_,xr⟩
    swap
    · exact small1025 R T ht xr _ pos l g
    apply (spread1024 S _ T ht lo hi late left c xs).1
    rw [ht] at xs xr
    have div := d (by omega) (by omega)
    intro x mx y my
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (dvd_trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (g x mx y my)) div)
  have f := xs
  have g := xr
  rw [ht] at f g
  have same : S.card=R.card := by omega
  rcases xs with u|⟨l,u⟩
  · exact full1025 S R T U ht late lo hi same left right sub dis c e u (by rw [← eq,← same,u])
  exact single1021 S R T U ht (by omega) same left right sub dis c e u (by rw [← same,← eq,u])
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma cost1027 (S O T : Finset G) (ht : T.card = 3) (dis : Disjoint S O) :
    charge991 S O T + 3*(cross S O T).card + (heavy992 S O T).card ≤
      5*(diffSet S T).card + S.card*T.card := by
  have b (x : G) :
      share991 (hit T S x).card (hit T O x).card + 3*(if x ∈ cross S O T then 1 else 0) +
        (if x ∈ heavy992 S O T then 1 else 0) ≤
      5*(if x ∈ diffSet S T then 1 else 0)+(hit T S x).card := by
    have pos := positive966 T S x
    unfold share991
    by_cases h : x ∈ cross S O T
    · have h' : x ∈ diffSet S T := (mem_filter.mp h).1
      have m := (positive966 T O x).mpr (in_diff.mpr (mem_filter.mp h).2)
      have sum : (hit T S x).card + (hit T O x).card ≤ 3 := by
        have sep : Disjoint (hit T S x) (hit T O x) :=
          disjoint_left.mpr fun _ a b => disjoint_left.mp dis (mem_filter.mp a).2 (mem_filter.mp b).2
        rw [← card_union_of_disjoint sep,← ht]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have := pos.mpr h'
      simp only [heavy992,mem_filter,h,true_and,if_true,h']
      split_ifs <;> omega
    simp only [heavy992,mem_filter,h,false_and,if_false,← pos]
    split_ifs <;> omega
  have count (V : Finset G) : (∑ x, if x ∈ V then 1 else 0 : ℕ) = V.card := by
    rw [← card_filter]; simp
  have mass : (∑ x, (hit T S x).card) = S.card*T.card := by
    simpa [mul_comm] using (anchor_count T S fun _ => 1).symm
  have le := sum_le_sum (s:=univ) (fun x _ => b x)
  simp only [sum_add_distrib,← mul_sum,count,mass] at le
  exact le

def exception1027 (S U T : Finset G) (k : ℕ) :=
  S.card=k ∧ (cross S (U \ S) T).Nonempty ∧ tri944 k < charge991 S (U \ S) T

lemma shared1027 (S U T : Finset G) (ht : T.card=3) (lock : tight S (U \ S) T)
    (share : (cross S (U \ S) T).Nonempty) :
    let O := U \ S
    charge991 S O T ≤ 18*S.card - 6 ∧
    (exception1027 S U T 4 → (diffSet S T).card=12 ∧ (cross S O T).card=2 ∧
      (privateShifts S O T).card=10) ∧
    (exception1027 S U T 3 → 6 ≤ (privateShifts S O T).card ∧
      ((diffSet S T).card=9 ∧ (cross S O T).card ≤ 3 ∨
       (diffSet S T).card=8 ∧ (cross S O T).card=2 ∧ heavy992 S O T=∅)) := by
  obtain ⟨x,hx⟩ := share
  have two := cross_ge_two dis1006 (by omega : 3 ≤ T.card) lock x hx
  have cap : (diffSet S T).card ≤ S.card*3 :=
    card_image_le.trans (by rw [card_product,ht])
  have b := cost1027 S _ T ht (dis1006 (U:=U))
  rw [ht] at b
  have sp := split964 S (U \ S) T
  dsimp only
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨h,_,c⟩
    change 63 < _ at c
    omega
  rintro ⟨h,_,c⟩
  change 42 < _ at c
  refine ⟨by omega,?_⟩
  by_cases e : (diffSet S T).card=9
  · exact .inl ⟨e,by omega⟩
  exact .inr ⟨by omega,by omega,card_eq_zero.mp (by omega)⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

open scoped Classical in
theorem cost1028 (S U T : Finset (Fin n)) (ht : T.card=3) (lo : 3 ≤ S.card)
    (lock : tight S (U \ S) T) :
    charge991 S (U \ S) T ≤ tri944 S.card + 12*(if high1026 S U T then 1 else 0)
      + 6*(if exception1027 S U T 3 then 1 else 0)
      + 3*(if exception1027 S U T 4 then 1 else 0) := by
  have cap := plain1012 S (U \ S) T
  have le : (diffSet S T).card ≤ S.card*3 :=
    card_image_le.trans (by rw [card_product,ht])
  by_cases large : 6 ≤ S.card
  · rw [show tri944 S.card=18*S.card by simp [tri944,not_lt.mpr large,show ¬S.card ≤ 2 by omega]]
    omega
  by_cases ok : charge991 S (U \ S) T ≤ tri944 S.card
  · omega
  have eq : tri944 S.card=21*(S.card-1) := by simp [tri944,show ¬S.card ≤ 2 by omega,show S.card < 6 by omega]
  rcases (cross S (U \ S) T).eq_empty_or_nonempty with c|c
  · have h : high1026 S U T := by
      refine ⟨lock,c,lo,by omega,?_⟩
      rw [ht]
      omega
    rw [if_pos h]
    omega
  have b := (shared1027 S U T ht lock c).1
  by_cases h : S.card=3
  · have w : exception1027 S U T 3 := ⟨h,c,by rw [← h];omega⟩
    rw [if_pos w]
    omega
  have k : S.card=4 := by omega
  have w : exception1027 S U T 4 := ⟨k,c,by rw [← k];omega⟩
  rw [if_pos w]
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem obstruction1029 (A : Finset I) (R : I → Finset (Fin n)) (U T : Finset (Fin n))
    (ht : T.card=3) (late : late1024 T) (size : ∀ i ∈ A, 3 ≤ (R i).card)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ A.biUnion R)
    (dis : Set.PairwiseDisjoint (A : Set I) R)
    (fail : ∀ x, x ∈ diffSet U T) (locked : ∀ i ∈ A, tight (R i) (U \ R i) T)
    (room : (∑ i ∈ A, tri944 (R i).card) + 42 < 6*n) :
    ∃ D ⊆ A, ∃ E ⊆ A, 10 < 2*D.card+E.card ∧
      (∀ i ∈ D, exception1027 (R i) U T 3) ∧ (∀ i ∈ E, exception1027 (R i) U T 4) := by
  classical
  let C := A.filter fun i => high1026 (R i) U T
  let D := A.filter fun i => exception1027 (R i) U T 3
  let E := A.filter fun i => exception1027 (R i) U T 4
  have one : C.card ≤ 1 := by
    refine card_le_one.mpr fun i m j p => ?_
    obtain ⟨a,u⟩ := mem_filter.mp m
    obtain ⟨b,v⟩ := mem_filter.mp p
    by_contra ne
    exact single1026 (R i) (R j) T U ht late u v (sub _ b) (dis a b ne)
  have point (i) (hi : i ∈ A) :
      charge991 (R i) (U \ R i) T ≤ tri944 (R i).card + 12*(if i ∈ C then 1 else 0)
      + 6*(if i ∈ D then 1 else 0) + 3*(if i ∈ E then 1 else 0) := by
    simpa only [C,D,E,mem_filter,hi,true_and] using cost1028 (R i) U T ht (size i hi) (locked i hi)
  have count (V : Finset I) (p : V ⊆ A) :
      (∑ i ∈ A, if i ∈ V then 1 else 0 : ℕ) = V.card := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr p]
  have sum := (covered991 A R U ∅ T sub (by simpa using cover) fail).trans
    (Nat.add_le_add_left (sum_le_sum point) _)
  have ca : C ⊆ A := filter_subset _ _
  have da : D ⊆ A := filter_subset _ _
  have ea : E ⊆ A := filter_subset _ _
  rw [Fintype.card_fin,card_empty,zero_mul,mul_zero,zero_add,sum_add_distrib,
    sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,count C ca,count D da,count E ea] at sum
  exact ⟨D,da,E,ea,by omega,fun _ m => (mem_filter.mp m).2,fun _ m => (mem_filter.mp m).2⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma load1031 (w z : ℕ) (h : w+z ≤ 3) :
    share991 w z + 2*(w*(w+z-1)) ≤ 6*w := by
  unfold share991
  rcases (by omega : w=0 ∨ w=1 ∨ w=2 ∨ w=3) with rfl|rfl|rfl|rfl <;>
    split_ifs <;> omega

lemma slack1031 (T U S : Finset G) (ht : T.card=3) (sub : S ⊆ U) :
    charge991 S (U \ S) T + 2*(∑ t ∈ T, ∑ s ∈ S, ((hit T U (s-t)).card-1)) ≤ 18*S.card := by
  have point (x) : share991 (hit T S x).card (hit T (U \ S) x).card +
      2*((hit T S x).card*((hit T U x).card-1)) ≤ 6*(hit T S x).card := by
    have eq : hit T (U \ S) x = hit T U x \ hit T S x := by
      ext y
      simp only [hit,mem_filter,mem_sdiff]
      tauto
    have le : hit T S x ⊆ hit T U x :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,sub (mem_filter.mp h).2⟩
    have add : (hit T S x).card+(hit T (U \ S) x).card=(hit T U x).card := by
      rw [eq,add_comm,card_sdiff_add_card_eq_card le]
    have z := load1031 _ _ (add.le.trans ((card_le_card (filter_subset _ _)).trans ht.le))
    rwa [add] at z
  have mass : (∑ x, (hit T S x).card) = S.card*T.card := by
    simpa [mul_comm] using (anchor_count T S fun _ => 1).symm
  have b := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [sum_add_distrib,← mul_sum,← mul_sum,mass,ht] at b
  rw [anchor_count T S (fun x => (hit T U x).card-1)]
  unfold charge991
  exact b.trans (by omega)

lemma free1031 (T U S : Finset G) (ht : T.card=3) (sub : S ⊆ U)
    (price : 18*S.card < charge991 S (U \ S) T + 12) :
    ∃ t ∈ T, ∃ u ∈ T, u ≠ t ∧ ∀ s ∈ S, s+(u-t) ∉ U := by
  by_contra! no
  have point (t) (mt : t ∈ T) : 2 ≤ ∑ s ∈ S, ((hit T U (s-t)).card-1) := by
    let V := fun s => (hit T U (s-t)).erase t
    have v (s) (m : s ∈ S) : (V s).card = (hit T U (s-t)).card-1 :=
      card_erase_of_mem (mem_filter.mpr ⟨mt,by simpa using sub m⟩)
    have le : T.erase t ⊆ S.biUnion V := by
      intro u mu
      obtain ⟨ne,h⟩ := mem_erase.mp mu
      obtain ⟨s,m,k⟩ := no _ mt _ h ne
      refine mem_biUnion.mpr ⟨s,m,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨h,?_⟩⟩⟩
      rwa [show u+(s-t)=s+(u-t) by abel]
    have b := (card_le_card le).trans card_biUnion_le
    rw [card_erase_of_mem mt,ht,sum_congr rfl v] at b
    exact b
  have b := sum_le_sum point
  rw [sum_const,smul_eq_mul,ht] at b
  have z := slack1031 T U S ht sub
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def over1032 (S U T : Finset G) :=
  tight S (U \ S) T ∧ (exception1027 S U T 3 ∨ exception1027 S U T 4)

lemma info1032 (S U T : Finset G) (ht : T.card=3) (a : over1032 S U T) :
    3 ≤ S.card ∧ S.card ≤ 4 ∧ 18*S.card < charge991 S (U \ S) T+12 ∧
    3*S.card ≤ (privateShifts S (U \ S) T).card + 3 := by
  obtain ⟨lock,e|e⟩ := a
  · have b := (shared1027 S U T ht lock e.2.1).2.2 e
    have z := e.2.2
    change 42 < _ at z
    rw [e.1]
    omega
  have b := (shared1027 S U T ht lock e.2.1).2.1 e
  have z := e.2.2
  change 63 < _ at z
  rw [e.1]
  omega

lemma avoid1032 (S R T U : Finset G) (ht : T.card=3)
    (a : over1032 S U T) (b : over1032 R U T) (sub : R ⊆ U) (dis : Disjoint S R)
    (d : G) (move : ∀ s ∈ S, s+d ∈ R) : False := by
  obtain ⟨lo,_,_,p⟩ := info1032 S U T ht a
  obtain ⟨_,_,bound,q⟩ := info1032 R U T ht b
  obtain ⟨u,_,t,_,_,f⟩ := free1031 T U R ht sub bound
  have e := exchange1020 S R U T a.1 b.1 sub dis d move (t-u) f
  rw [ht] at e
  omega

omit [Fintype G] in
lemma allow1032 {S O T : Finset G} {d : G} (m : d ∈ diffSet T T)
    (w : ∀ s ∈ S, s+d ∉ O) : d ∈ shifts S O T := mem_filter.mpr ⟨m,w⟩

lemma repeat1032 (S U T : Finset G) (ht : T.card=3) (a : over1032 S U T)
    (sub : S ⊆ U) :
    ∃ t ∈ T, ∃ u ∈ T, u ≠ t ∧ ∀ x ∈ privateShifts S (U \ S) T,
      x-(u-t) ∈ diffSet S T := by
  obtain ⟨t,mt,u,mu,ne,f⟩ := free1031 T U S ht sub (info1032 S U T ht a).2.2.1
  have m : u-t ∈ shifts S (U \ S) T := by
    refine allow1032 (in_diff.mpr ⟨t,mt,by simpa using mu⟩) ?_
    exact fun s ms h => f _ ms (mem_sdiff.mp h).1
  exact ⟨t,mt,u,mu,ne,fun x mx => private_minus_shifts a.1
    (in_diff.mpr ⟨_,m,by simpa using mx⟩)⟩
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
lemma singleton1033 (S T : Finset G) (full : (diffSet S T).card=S.card*T.card)
    (u t z : G) (line : T={t,u,z}) (ne : u ≠ t) (p : z ≠ t) (q : z ≠ u)
    (h : 2 • (u-t)=0) (s) (m : s ∈ S) : s-z+(u-t) ∉ diffSet S T := by
  intro hit
  have mt : t ∈ T := by simp [line]
  have mu : u ∈ T := by simp [line]
  have mz : z ∈ T := by simp [line]
  obtain ⟨v,mv,w⟩ := in_diff.mp hit
  rw [two_smul] at h
  simp only [line,mem_insert,mem_singleton] at mv
  rcases mv with e|e|e
  · rw [e,show s-z+(u-t)+t=s-z+u by abel] at w
    exact q (separate1022 S T full (s-z) z mz u mu (by simpa using m) w)
  · rw [e,show s-z+(u-t)+u=s-z+t+((u-t)+(u-t)) by abel,h,add_zero] at w
    exact p (separate1022 S T full (s-z) z mz t mt (by simpa using m) w)
  · rw [e,show s-z+(u-t)+z=s-t+u by abel] at w
    exact ne (separate1022 S T full (s-t) u mu t mt w (by simpa using m))

omit [Fintype G] in
lemma double1033 (S T : Finset G) (full : (diffSet S T).card=S.card*T.card)
    (u t z : G) (line : T={t,u,z}) (ne : u ≠ t) (p : z ≠ t) (q : z ≠ u)
    (h : 2 • (u-t)=0) (s) (m : s ∈ S)
    (a : s-t-(u-z) ∈ diffSet S T) (b : s-t-(t-z) ∈ diffSet S T) : False := by
  have mt : t ∈ T := by simp [line]
  have mu : u ∈ T := by simp [line]
  have mz : z ∈ T := by simp [line]
  obtain ⟨v,mv,w⟩ := in_diff.mp a
  simp only [line,mem_insert,mem_singleton] at mv
  rcases mv with e|e|e
  · rw [e,show s-t-(u-z)+t=s-u+z by abel] at w
    exact q (separate1022 S T full (s-u) z mz u mu w (by simpa using m))
  · rw [e,show s-t-(u-z)+u=s-t+z by abel] at w
    exact p (separate1022 S T full (s-t) z mz t mt w (by simpa using m))
  · rw [e] at w
    apply singleton1033 S T full u t z line ne p q h _ w
    rwa [show s-t-(u-z)+z-z+(u-t)=s-t-(t-z) by abel]
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma many1034 (S O T : Finset G)
    (full : (diffSet S T).card = S.card*T.card) :
    T.card ≤ (clean962 S O T).card+(cross S O T).card := by
  let D := T \ clean962 S O T
  have bad (t : G) (ht : t ∈ D) : ∃ s ∈ S, s-t ∈ cross S O T := by
    obtain ⟨m,h⟩ := mem_sdiff.mp ht
    by_contra! no
    exact h (mem_filter.mpr ⟨m,no⟩)
  have pick (t : G) : ∃ s, t ∈ D → s ∈ S ∧ s-t ∈ cross S O T := by
    by_cases h : t ∈ D
    · obtain ⟨s,a,b⟩ := bad _ h
      exact ⟨s,fun _ => ⟨a,b⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using pick
  have inj := card_image_iff.mp (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product])
  have le : D.card ≤ (cross S O T).card := by
    refine card_le_card_of_injOn (fun t => f t-t) (fun t ht => (hf t ht).2) ?_
    intro x hx y hy e
    have m (t) (ht : t ∈ D) : (f t,t) ∈ S ×ˢ T :=
      mem_product.mpr ⟨(hf t ht).1,(mem_sdiff.mp ht).1⟩
    exact congrArg Prod.snd (inj (m x hx) (m y hy) e)
  have eq : D.card + (clean962 S O T).card = T.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

lemma noPolar1034 (S T U : Finset G) (ht : T.card=3) (polar : polar1024 T)
    (lock : tight S (U \ S) T) (exp : exception1027 S U T 4) : False := by
  obtain ⟨size,busy,_⟩ := (shared1027 S U T ht lock exp.2.1).2.1 exp
  have full : (diffSet S T).card=S.card*T.card := by rw [size,ht,exp.1]
  have low := many1034 S (U \ S) T full
  obtain ⟨c,mc⟩ := card_pos.mp (show 0 < (clean962 S (U \ S) T).card by omega)
  obtain ⟨l,clr⟩ := mem_filter.mp mc
  have move (v) (mv : v ∈ T) : ∃ s ∈ S, ∀ b ∈ T, s-v-(b-c) ∈ diffSet S T := by
    obtain ⟨x,m,n⟩ := exists_mem_notMem_of_card_lt_card
      (show (cross S (U \ S) T).card < (shift S v).card by rw [shift_size,exp.1];omega)
    rw [shift_mem] at m
    have d : x ∈ diffSet S T := in_diff.mpr ⟨v,mv,m⟩
    have p : x ∈ privateShifts S (U \ S) T :=
      mem_sdiff.mpr ⟨d,fun h => n (cross1003.mpr ⟨d,in_diff.mp h⟩)⟩
    refine ⟨x+v,m,fun b mb => private_minus_shifts lock
      (in_diff.mpr ⟨_,clean_shifts l clr b mb,by simpa using p⟩)⟩
  obtain ⟨u,mu,t,mt,ne,h⟩ := polar
  obtain ⟨z,line,p,q⟩ := third1022 T ht t u mt mu ne
  have mz : z ∈ T := by simp [line]
  simp only [line,mem_insert,mem_singleton] at l
  rcases l with e|e|e
  · obtain ⟨s,m,b⟩ := move z mz
    have a := b u mu
    rw [e,show s-z-(u-t)=s-z+(u-t) by
      rw [two_smul] at h
      rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_right h]] at a
    exact singleton1033 S T full u t z line ne p q h s m a
  · obtain ⟨s,m,b⟩ := move z mz
    have a := b t mt
    rw [e,show s-z-(t-u)=s-z+(u-t) by abel] at a
    exact singleton1033 S T full u t z line ne p q h s m a
  · obtain ⟨s,m,b⟩ := move t mt
    rw [e] at b
    exact double1033 S T full u t z line ne p q h s m (b u mu) (b t mt)
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma avoidPair1036 (S T U : Finset G) (ht : T.card=3) (a : exception1027 S U T 3)
    (lock : tight S (U \ S) T) (u t : G) (mu : u ∈ T) (mt : t ∈ T) (ne : u ≠ t)
    (h : 2 • (u-t)=0) (s) (m : s ∈ S) : s+(u-t) ∉ S := by
  intro w
  have b := (shared1027 S U T ht lock a.2.1).2.2 a
  let R := ((S ×ˢ T).erase (s,t)).erase (s,u)
  have size : R.card=7 := by
    have q : (s,t) ∈ S ×ˢ T := mem_product.mpr ⟨m,mt⟩
    have p : (s,u) ∈ (S ×ˢ T).erase (s,t) :=
      mem_erase.mpr ⟨fun e => ne (Prod.mk.inj e).2,mem_product.mpr ⟨m,mu⟩⟩
    unfold R
    rw [card_erase_of_mem p,card_erase_of_mem q,card_product,ht,a.1]
  have next (v) (mv : v ∈ T) : (s+(u-t),v) ∈ R := by
    have n : s+(u-t) ≠ s := by simpa using (sub_ne_zero.mpr ne)
    exact mem_erase.mpr ⟨fun e => n (Prod.mk.inj e).1,mem_erase.mpr
      ⟨fun e => n (Prod.mk.inj e).1,mem_product.mpr ⟨w,mv⟩⟩⟩
  have sub : diffSet S T ⊆ R.image (fun z => z.1-z.2) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    by_cases e : p=(s,t)
    · subst p
      exact mem_image.mpr ⟨_,next u mu,show s+(u-t)-u=s-t by abel⟩
    by_cases f : p=(s,u)
    · subst p
      rw [two_smul] at h
      exact mem_image.mpr ⟨_,next t mt,show s+(u-t)-t=s-u by
        rw [show s+(u-t)-t=s-u+((u-t)+(u-t)) by abel,h,add_zero]⟩
    exact mem_image.mpr ⟨p,mem_erase.mpr ⟨f,mem_erase.mpr ⟨e,hp⟩⟩,rfl⟩
  have z := (card_le_card sub).trans card_image_le
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma pool1039 (D : Finset I) (V : I → Finset (Fin n)) (h : Fin n) (nz : h ≠ 0)
    (two : 2 • h = 0)
    (size : ∀ i ∈ D, (V i).card = 3)
    (zero : ∀ i ∈ D, 0 ∈ V i)
    (sub : ∀ i ∈ D, V i ⊆ kernel974 n 6)
    (avoid : ∀ i ∈ D, ∀ x ∈ V i, x+h ∉ V i)
    (inj : Set.InjOn V (D : Set I)) : D.card ≤ 5 := by
  let P := kernel974 n 6 \ {0,h}
  have hh : 6 • h = 0 := by rw [show 6=3*2 by decide,mul_smul,two,smul_zero]
  have low : ({0,h} : Finset (Fin n)) ⊆ kernel974 n 6 := by
    refine insert_subset (mem_filter.mpr ⟨mem_univ _,smul_zero _⟩) ?_
    exact singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have sizeP : P.card ≤ 4 := by
    have z := card_sdiff_add_card_eq_card low
    rw [card_pair nz.symm] at z
    have := small974 (n:=n) 6 (by decide)
    unfold P
    omega
  have move (x) (m : x ∈ P) : x+h ∈ P := by
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    simp only [mem_insert,mem_singleton,not_or] at b
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [smul_add,(mem_filter.mp a).2,hh,add_zero]
    rw [two_smul] at two
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun e => b.2 (add_right_cancel (e.trans two.symm)),
      fun e => b.1 (add_right_cancel (e.trans (zero_add h).symm))⟩
  let F := fun i => (V i).erase 0
  have belongs (i) (m : i ∈ D) : F i ∈ P.powersetCard 2 := by
    refine mem_powersetCard.mpr ⟨?_,by unfold F;rw [card_erase_of_mem (zero i m),size i m]⟩
    intro x hx
    obtain ⟨ne,a⟩ := mem_erase.mp hx
    have out := avoid i m _ (zero i m)
    rw [zero_add] at out
    exact mem_sdiff.mpr ⟨sub i m a,by simp [ne,show x ≠ h from fun e => out (e ▸ a)]⟩
  have f : Set.InjOn F (D : Set I) := by
    intro i m j p e
    apply inj m p
    have z := congrArg (fun s : Finset (Fin n) => insert 0 s) e
    simpa only [F,insert_erase (zero i m),insert_erase (zero j p)] using z
  rcases P.eq_empty_or_nonempty with e|⟨x,m⟩
  · have l := card_le_card_of_injOn F (fun i a => belongs i a) f
    rw [card_powersetCard,e,card_empty] at l
    exact l.trans (by decide)
  have pair : ({x,x+h} : Finset (Fin n)) ∈ P.powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset m (singleton_subset_iff.mpr (move x m)),
      card_pair (Ne.symm (by simpa using nz))⟩
  have bound : D.card ≤ ((P.powersetCard 2).erase {x,x+h}).card := by
    refine card_le_card_of_injOn F ?_ f
    intro i a
    refine mem_erase.mpr ⟨fun eq => ?_,belongs i a⟩
    have j : x ∈ F i := by simp [eq]
    have k : x+h ∈ F i := by simp [eq]
    exact avoid i a x (mem_of_mem_erase j) (mem_of_mem_erase k)
  rw [card_erase_of_mem pair,card_powersetCard] at bound
  have z := Nat.choose_le_choose 2 sizeP
  change _ ≤ 6 at z
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma unique1040 (x y : Fin n) (nx : x ≠ 0) (ny : y ≠ 0)
    (a : 2 • x=0) (b : 2 • y=0) : x=y := by
  by_contra e
  have sub : ({x,y,0} : Finset (Fin n)) ⊆ kernel974 n 2 := by
    refine insert_subset (mem_filter.mpr ⟨mem_univ _,a⟩) ?_
    exact insert_subset (mem_filter.mpr ⟨mem_univ _,b⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,smul_zero _⟩))
  have z := (card_le_card sub).trans (small974 _ (by decide))
  simp [nx,ny,e] at z

theorem limit1040 (D : Finset I) (R : I → Finset (Fin n)) (U T : Finset (Fin n))
    (ht : T.card=3) (polar : polar1024 T)
    (prev : ∀ i ∈ D, rigid975 (R i) 6 ∨ polar1024 (R i))
    (sub : ∀ i ∈ D, R i ⊆ U) (dis : Set.PairwiseDisjoint (D : Set I) R)
    (lock : ∀ i ∈ D, tight (R i) (U \ R i) T)
    (bad : ∀ i ∈ D, exception1027 (R i) U T 3) : D.card ≤ 5 := by
  obtain ⟨u,mu,t,mt,ne,h⟩ := polar
  have avoid (i) (m : i ∈ D) := avoidPair1036 _ _ _ ht (bad i m) (lock i m) u t mu mt ne h
  have rigid (i) (m : i ∈ D) : rigid975 (R i) 6 := by
    rcases prev i m with c|⟨x,mx,y,my,e,k⟩
    · exact c
    have q := unique1040 _ _ (sub_ne_zero.mpr ne) (sub_ne_zero.mpr e) h k
    exact (avoid i m _ my (by rw [q,add_sub_cancel];exact mx)).elim
  have pick (i : I) : ∃ x, i ∈ D → x ∈ R i := by
    by_cases m : i ∈ D
    · obtain ⟨x,p⟩ := card_pos.mp (show 0 < (R i).card by rw [(bad i m).1];decide)
      exact ⟨x,fun _ => p⟩
    exact ⟨0,fun c => (m c).elim⟩
  choose x hit using pick
  let V := fun i => shift (R i) (x i)
  apply pool1039 D V (u-t) (sub_ne_zero.mpr ne) h
  · intro i m;rw [show V i=shift (R i) (x i) from rfl,shift_size,(bad i m).1]
  · intro i m;exact (shift_mem _ _ _).mpr (by simpa using hit i m)
  · intro i m y a
    obtain ⟨z,p,rfl⟩ := mem_image.mp a
    exact mem_filter.mpr ⟨mem_univ _,rigid i m _ p _ (hit i m)⟩
  · intro i m y a b
    have g := (shift_mem _ _ _).mp b
    rw [add_right_comm] at g
    exact avoid i m _ ((shift_mem _ _ _).mp a) g
  intro i m j p e
  by_contra diff
  have cost (l) (q : l ∈ D) : over1032 (R l) U T := ⟨lock _ q,.inl (bad _ q)⟩
  apply avoid1032 _ _ _ _ ht (cost _ m) (cost _ p) (sub _ p) (dis m p diff) (x j-x i)
  intro z mz
  have w : z-x i ∈ V i := mem_image_of_mem _ mz
  rw [e] at w
  rw [show z+(x j-x i)=z-x i+x j by abel]
  exact (shift_mem _ _ _).mp w
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma shiftRigid1041 (S : Finset (Fin n)) (d : Fin n) (k : ℕ) (h : rigid975 S k) :
    rigid975 (shift S d) k := by
  intro a ma b mb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ma
  obtain ⟨y,hy,rfl⟩ := mem_image.mp mb
  rw [sub_sub_sub_cancel_right]
  exact h _ hx _ hy

lemma shiftPolar1041 (S : Finset (Fin n)) (d : Fin n) (h : polar1024 S) :
    polar1024 (shift S d) := by
  obtain ⟨u,mu,t,mt,ne,e⟩ := h
  exact ⟨u-d,mem_image_of_mem _ mu,t-d,mem_image_of_mem _ mt,
    fun z => ne (sub_left_inj.mp z),by rwa [sub_sub_sub_cancel_right]⟩

theorem insert1041 (A : Finset I) (R : I → Finset (Fin n)) (U T : Finset (Fin n))
    (ht : T.card=3) (polar : polar1024 T) (size : ∀ i ∈ A, 3 ≤ (R i).card)
    (prev : ∀ i ∈ A, (R i).card=3 → rigid975 (R i) 6 ∨ polar1024 (R i))
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ A.biUnion R)
    (dis : Set.PairwiseDisjoint (A : Set I) R)
    (fail : ∀ x, x ∈ diffSet U T) (locked : ∀ i ∈ A, tight (R i) (U \ R i) T)
    (room : (∑ i ∈ A, tri944 (R i).card) + 42 < 6*n) : False := by
  obtain ⟨D,da,E,ea,large,d,e⟩ :=
    obstruction1029 A R U T ht (.inr polar) size sub cover dis fail locked room
  have empty : E=∅ := eq_empty_of_forall_notMem fun i m =>
    noPolar1034 _ _ _ ht polar (locked i (ea m)) (e i m)
  have small := limit1040 D R U T ht polar (fun i m => prev _ (da m) (d i m).1)
    (fun i m => sub i (da m)) (fun _ m _ p => dis (da m) (da p)) (fun i m => locked i (da m)) d
  rw [empty,card_empty] at large
  omega

theorem polar1041 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (w : Fin n → Fin n) (old : placed V A w)
    (size : ∀ i ∈ A, 3 ≤ (V i).card)
    (prev : ∀ i ∈ A, (V i).card=3 → rigid975 (V i) 6 ∨ polar1024 (V i))
    (t : Fin n) (out : t ∉ A) (ht : (V t).card=3) (polar : polar1024 (V t)) :
    ∃ g, placed V (insert t A) g := by
  by_contra no
  obtain ⟨fail,locked⟩ := stuck981 V A w old t no
  let R := fun i => shift (V i) (w i)
  have eq (i) : (R i).card = (V i).card := shift_size _ _
  refine insert1041 A R (used981 V A w) (V t) ht polar (fun i m => by rw [eq];exact size _ m)
    ?_ (fun i m x p => mem_biUnion.mpr ⟨i,m,p⟩) (fun _ m => m)
    (fun _ m _ p => old _ m _ p) fail locked ?_
  · intro i m h
    rw [eq] at h
    exact (prev i m h).imp (shiftRigid1041 _ _ _) (shiftPolar1041 _ _)
  have b := budget.2.2.2.2.2.2.1
  have l := (sum_le_sum_of_subset (subset_univ (insert t A)) :
    ∑ i ∈ insert t A, tri944 (V i).card ≤ ∑ i, tri944 (V i).card)
  rw [sum_insert out,ht,show tri944 3=42 by rfl,add_comm] at l
  simp only [eq]
  exact l.trans_lt b
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def early1042 (S : Finset (Fin n)) := S.card=3 ∧ rigid975 S 6 ∧ ¬polar1024 S

lemma half1042 (x y : Fin n) (h : 6 • (x-y)=0) : 2 • (3 • x-3 • y)=0 := by
  rw [← smul_sub,← mul_smul]
  exact h

lemma other1042 (T : Finset (Fin n)) (early : early1042 T) (no : ¬rigid975 T 3) :
    ∃ x ∈ T, ∀ y ∈ T, y ≠ x → 3 • (y-x) ≠ 0 := by
  unfold rigid975 at no
  push Not at no
  obtain ⟨u,mu,t,mt,nz⟩ := no
  obtain ⟨v,line,p,q⟩ := third1022 T early.1 t u mt mu (by intro e;simp [e] at nz)
  rw [smul_sub,sub_ne_zero] at nz
  by_cases a : 3 • v=3 • t
  · refine ⟨u,mu,?_⟩
    intro y my ne
    rw [smul_sub,sub_ne_zero]
    simp only [line,mem_insert,mem_singleton] at my
    rcases my with e|e|e
    · rwa [e,ne_comm]
    · exact (ne e).elim
    · rw [e,a];exact nz.symm
  refine ⟨t,mt,?_⟩
  intro y my ne
  rw [smul_sub,sub_ne_zero]
  simp only [line,mem_insert,mem_singleton] at my
  rcases my with e|e|e
  · exact (ne e).elim
  · rwa [e]
  · rwa [e]

lemma antipode1042 (T : Finset (Fin n)) (early : early1042 T) (no : ¬rigid975 T 3) :
    ∃ h : Fin n, h ≠ 0 ∧ 2 • h=0 := by
  unfold rigid975 at no
  push Not at no
  obtain ⟨u,mu,t,mt,nz⟩ := no
  exact ⟨_,nz,by rw [← mul_smul];exact early.2.1 u mu t mt⟩

lemma shape1042 (T : Finset (Fin n)) (early : early1042 T) (no : ¬rigid975 T 3) (h : Fin n)
    (nz : h ≠ 0) (two : 2 • h=0) :
    ∃ x ∈ T, shift T x = insert 0 ((shift (kernel974 n 3) (-h)).erase h) := by
  obtain ⟨x,mx,a⟩ := other1042 T early no
  let V := shift (kernel974 n 3) (-h)
  have mh : h ∈ V := (shift_mem _ _ _).mpr (by
    rw [add_neg_cancel];exact mem_filter.mpr ⟨mem_univ _,smul_zero _⟩)
  refine ⟨x,mx,eq_of_subset_of_card_le ?_ ?_⟩
  · intro z mz
    obtain ⟨y,my,rfl⟩ := mem_image.mp mz
    by_cases e : y=x
    · simp [e]
    have d := early.2.1 y my x mx
    have eq := unique1040 _ _ (a y my e) nz (by rw [← mul_smul];exact d) two
    refine mem_insert.mpr (.inr (mem_erase.mpr ⟨?_,?_⟩))
    · intro w
      exact early.2.2 ⟨y,my,x,mx,e,by rwa [w]⟩
    rw [shift_mem]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← sub_eq_add_neg,smul_sub,eq,show (3:ℕ)=2+1 by decide,succ_nsmul,two,zero_add,sub_self]
  · have z := card_insert_le 0 (V.erase h)
    rw [card_erase_of_mem mh,show V.card=(kernel974 n 3).card from shift_size _ _] at z
    rw [shift_size,early.1]
    have := small974 (n:=n) 3 (by decide)
    exact z.trans (by omega)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma bound1043 (S T : Finset (Fin n)) (k : ℕ) (pos : 0 < k)
    (a : rigid975 S k) (b : rigid975 T k) : (diffSet S T).card ≤ k := by
  rcases (diffSet S T).eq_empty_or_nonempty with e|⟨x,m⟩
  · rw [e,card_empty];omega
  have sub : shift (diffSet S T) x ⊆ kernel974 n k := by
    intro y my
    obtain ⟨z,mz,rfl⟩ := mem_image.mp my
    exact mem_filter.mpr ⟨mem_univ _,diff975 a b z mz x m⟩
  simpa using (card_le_card sub).trans (small974 k pos)

lemma joint1043 (S R T : Finset (Fin n)) :
    diffSet (S ∪ R) T = diffSet S T ∪ diffSet R T := by
  ext x
  simp only [in_diff,mem_union]
  constructor
  · rintro ⟨u,m,h|h⟩
    · exact .inl ⟨u,m,h⟩
    · exact .inr ⟨u,m,h⟩
  rintro (⟨u,m,h⟩|⟨u,m,h⟩)
  · exact ⟨u,m,.inl h⟩
  · exact ⟨u,m,.inr h⟩

lemma save1043 (U Y Z T : Finset (Fin n)) (ht : T.card=3) (t : rigid975 T 6)
    (r : rigid975 (Y ∪ Z) 6) (meet : ¬Disjoint Z U) :
    (diffSet (Y ∪ U) T).card ≤ (diffSet U T).card + 3 := by
  obtain ⟨x,m,p⟩ := not_disjoint_iff.mp meet
  let X := diffSet (Y ∪ Z) T
  have cap : X.card ≤ 6 := bound1043 _ _ _ (by decide) r t
  have sub : diffSet (Y ∪ U) T ⊆ X ∪ diffSet U T := by
    rw [joint1043]
    unfold X
    rw [joint1043]
    exact union_subset_union subset_union_left (Finset.Subset.refl _)
  have low : 3 ≤ (X ∩ diffSet U T).card := by
    rw [← ht]
    apply card_le_card_of_injOn (fun v => x-v) _ (fun _ _ _ _ e => sub_right_inj.mp e)
    intro v mv
    exact mem_inter.mpr ⟨in_diff.mpr ⟨v,mv,by rw [sub_add_cancel];exact mem_union_right _ m⟩,
      in_diff.mpr ⟨v,mv,by simpa using p⟩⟩
  have := card_union_add_card_inter X (diffSet U T)
  have := card_le_card sub
  omega

lemma join1043 (U Y T : Finset (Fin n)) (k : ℕ) (pos : 0 < k)
    (a : rigid975 Y k) (b : rigid975 T k) :
    (diffSet (Y ∪ U) T).card ≤ (diffSet U T).card + k := by
  rw [joint1043,add_comm]
  exact (card_union_le _ _).trans (Nat.add_le_add_right (bound1043 _ _ _ pos a b) _)

lemma available1043 (U T : Finset (Fin n)) (room : (diffSet U T).card < n) :
    ∃ d, Disjoint (shift T d) U := by
  obtain ⟨a,_,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (diffSet U T).card < (univ : Finset (Fin n)).card by simpa)
  refine ⟨-a,disjoint_left.mpr fun x mx m => miss (in_diff.mpr ⟨x+ -a,(shift_mem _ _ _).mp mx,?_⟩)⟩
  rwa [show a+(x+ -a)=x by abel]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma norm1044 (S : Finset (Fin n)) (size : S.card=3) (r : rigid975 S 3) :
    ∃ x, shift S x = kernel974 n 3 := by
  obtain ⟨x,m⟩ := card_pos.mp (by omega : 0 < S.card)
  refine ⟨x,eq_of_subset_of_card_le ?_ (by rw [shift_size,size];exact small974 _ (by decide))⟩
  intro z mz
  obtain ⟨u,mu,rfl⟩ := mem_image.mp mz
  exact mem_filter.mpr ⟨mem_univ _,r _ mu _ m⟩

lemma mate1044 (S R : Finset (Fin n)) (a : early1042 S) (b : early1042 R)
    (same : rigid975 S 3 ↔ rigid975 R 3) (h : Fin n) (nz : h ≠ 0) (two : 2 • h=0)
    (d : Fin n) : ∃ e, Disjoint (shift R e) (shift S d) ∧
      rigid975 (shift R e ∪ shift S d) 6 := by
  have eq : ∃ x y, shift S x=shift R y := by
    by_cases c : rigid975 S 3
    · obtain ⟨x,u⟩ := norm1044 S a.1 c
      obtain ⟨y,v⟩ := norm1044 R b.1 (same.mp c)
      exact ⟨x,y,u.trans v.symm⟩
    obtain ⟨x,_,u⟩ := shape1042 S a c h nz two
    obtain ⟨y,_,v⟩ := shape1042 R b (mt same.mpr c) h nz two
    exact ⟨x,y,u.trans v.symm⟩
  obtain ⟨x,y,g⟩ := eq
  let e := d+y-x-h
  have move (u) (m : u ∈ shift R e) : u+d-h ∈ S := by
    have z : u+e-y ∈ shift R y := mem_image_of_mem _ ((shift_mem _ _ _).mp m)
    rw [← g,shift_mem,show u+e-y+x=u+d-h by unfold e;abel] at z
    exact z
  refine ⟨e,disjoint_left.mpr ?_,?_⟩
  · intro u m p
    have q := (shift_mem _ _ _).mp p
    apply a.2.2
    exact ⟨u+d,q,u+d-h,move u m,by rw [← sub_ne_zero,sub_sub_cancel];exact nz,by simpa using two⟩
  have eqv (u) (m : u ∈ shift R e ∪ shift S d) :
      ∃ s ∈ S, 6 • (u+d)=6 • s := by
    rcases mem_union.mp m with p|p
    · refine ⟨_,move _ p,?_⟩
      have z : 6 • h=0 := by rw [show 6=3*2 by decide,mul_smul,two,smul_zero]
      rw [smul_sub,z,sub_zero]
    exact ⟨_,(shift_mem _ _ _).mp p,rfl⟩
  intro u m v p
  obtain ⟨s,ms,l⟩ := eqv u m
  obtain ⟨t,mt,k⟩ := eqv v p
  rw [← add_sub_add_right_eq_sub u v d,smul_sub,l,k,← smul_sub]
  exact a.2.1 s ms t mt

lemma match1044 (V : I → Finset (Fin n)) (A : Finset I) (big : 3 ≤ A.card) :
    ∃ i ∈ A, ∃ j ∈ A, j ≠ i ∧ (rigid975 (V i) 3 ↔ rigid975 (V j) 3) := by
  classical
  by_contra bad
  have no (i) (m : i ∈ A) (j) (p : j ∈ A) (ne : j ≠ i)
      (e : rigid975 (V i) 3 ↔ rigid975 (V j) 3) := bad ⟨i,m,j,p,ne,e⟩
  let B := A.filter fun i => rigid975 (V i) 3
  have l : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro i m j p
    obtain ⟨u,r⟩ := mem_filter.mp m
    obtain ⟨v,s⟩ := mem_filter.mp p
    by_contra ne
    exact no i u j v (Ne.symm ne) (iff_of_true r s)
  have q : (A \ B).card ≤ 1 := by
    apply card_le_one.mpr
    intro i m j p
    obtain ⟨u,r⟩ := mem_sdiff.mp m
    obtain ⟨v,s⟩ := mem_sdiff.mp p
    by_contra ne
    exact no i u j v (Ne.symm ne) (iff_of_false (fun a => r (mem_filter.mpr ⟨u,a⟩))
      (fun a => s (mem_filter.mpr ⟨v,a⟩)))
  have := card_sdiff_add_card_eq_card (show B ⊆ A from filter_subset _ _)
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*} [DecidableEq I]

lemma put1045 (V : I → Finset (Fin n)) (B : Finset I) (w : I → Fin n) (ok : placed V B w)
    (i : I) (out : i ∉ B) (d : Fin n) (free : Disjoint (shift (V i) d) (used981 V B w)) :
    ∃ g, placed V (insert i B) g ∧ used981 V (insert i B) g = shift (V i) d ∪ used981 V B w := by
  have move (s) (m : s ∈ V i) : s+(-d) ∉ used981 V B w :=
    disjoint_left.mp free ((shift_mem _ _ _).mpr (by simpa using m))
  have p := add981 V B w ok i (-d) move
  rw [neg_neg] at p
  refine ⟨_,p,?_⟩
  unfold used981
  rw [Finset.biUnion_insert,Function.update_self]
  congr 1
  apply biUnion_congr rfl
  intro j m
  rw [Function.update_of_ne (show j ≠ i by intro e;exact out (e ▸ m))]

def reserve1045 (m : ℕ) := if m ≤ 1 then 0 else 3*m

lemma charge1045 (A : Finset I) (i : I) (m : i ∈ A)
    (p q n : ℕ) (b : p + reserve1045 A.card < n)
    (le : q ≤ p+3 ∨ A.card ≤ 2 ∧ q ≤ p+6) (ne : (A.erase i).Nonempty) :
    q + reserve1045 (A.erase i).card < n := by
  have := card_pos.mpr ne
  rw [card_erase_of_mem m] at this ⊢
  unfold reserve1045 at *
  split_ifs at * <;> omega

lemma earlyPack1045 (V : I → Finset (Fin n)) (A B : Finset I) (w : I → Fin n)
    (ok : placed V B w) (sep : Disjoint A B)
    (early : ∀ i ∈ A, early1042 (V i))
    (room : ∀ i ∈ A, (diffSet (used981 V B w) (V i)).card + reserve1045 A.card < n) :
    ∃ g, placed V (A ∪ B) g := by
  induction A using Finset.strongInductionOn generalizing B w with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h|⟨t,mt⟩
    · exact ⟨w,by simpa [h] using ok⟩
    let U := used981 V B w
    have single (i) (m : i ∈ A) (d : Fin n) (f : Disjoint (shift (V i) d) U)
        (cost : ∀ j ∈ A.erase i,
          (diffSet (shift (V i) d ∪ U) (V j)).card ≤ (diffSet U (V j)).card+3 ∨
          A.card ≤ 2 ∧ (diffSet (shift (V i) d ∪ U) (V j)).card ≤ (diffSet U (V j)).card+6) :
        ∃ g, placed V (A ∪ B) g := by
      obtain ⟨v,p,e⟩ := put1045 V B w ok i (disjoint_left.mp sep m) d f
      have l : A.erase i ∪ insert i B=A ∪ B := by rw [union_insert,← insert_union,insert_erase m]
      rw [← l]
      refine ih _ (erase_ssubset m) _ _ p ?_ (fun _ q => early _ (mem_of_mem_erase q)) ?_
      · exact disjoint_left.mpr fun _ q r => disjoint_left.mp sep (mem_of_mem_erase q)
          ((mem_insert.mp r).resolve_left (mem_erase.mp q).1)
      intro j mj
      rw [e]
      exact charge1045 _ _ m _ _ _ (room j (mem_of_mem_erase mj)) (cost j mj) ⟨j,mj⟩
    have get (i) (m : i ∈ A) : ∃ d, Disjoint (shift (V i) d) U :=
      available1043 U (V i) ((Nat.le_add_right _ _).trans_lt (room _ m))
    by_cases small : A.card ≤ 2
    · obtain ⟨d,f⟩ := get _ mt
      exact single t mt d f fun j mj => .inr ⟨small,join1043 _ _ _ 6 (by decide)
        (shiftRigid1041 _ _ _ (early t mt).2.1) (early j (mem_of_mem_erase mj)).2.1⟩
    by_cases all : ∀ i ∈ A, rigid975 (V i) 3
    · obtain ⟨d,f⟩ := get _ mt
      exact single t mt d f fun j mj => .inl (join1043 _ _ _ 3 (by decide)
        (shiftRigid1041 _ _ _ (all t mt)) (all j (mem_of_mem_erase mj)))
    push Not at all
    obtain ⟨k,mk,r⟩ := all
    obtain ⟨h,nz,two⟩ := antipode1042 _ (early k mk) r
    obtain ⟨i,mi,j,mj,ne,e⟩ := match1044 V A (by omega)
    obtain ⟨d,f⟩ := get _ mi
    obtain ⟨b,dis,joint⟩ := mate1044 _ _ (early i mi) (early j mj) e h nz two d
    by_cases clear : Disjoint (shift (V j) b) U
    swap
    · rw [union_comm] at joint
      exact single i mi d f fun l ml => .inl
        (save1043 _ _ _ _ (early l (mem_of_mem_erase ml)).1
          (early l (mem_of_mem_erase ml)).2.1 joint clear)
    obtain ⟨v,p,eq⟩ := put1045 V B w ok i (disjoint_left.mp sep mi) d f
    have q : j ∉ insert i B := by simp [ne,disjoint_left.mp sep mj]
    obtain ⟨v',p',eq'⟩ := put1045 V _ v p j q b (by rw [eq]; exact disjoint_union_right.mpr ⟨dis,clear⟩)
    let D := (A.erase i).erase j
    have j' : j ∈ A.erase i := mem_erase.mpr ⟨ne,mj⟩
    have un : D ∪ insert j (insert i B) = A ∪ B := by
      unfold D
      rw [union_insert,← insert_union,insert_erase j',union_insert,← insert_union,insert_erase mi]
    rw [← un]
    have sub : D ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
    refine ih D (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset mi))
      _ _ p' ?_ (fun l ml => early l (sub ml)) ?_
    · apply disjoint_left.mpr
      intro l ml mb
      exact disjoint_left.mp sep (sub ml)
        ((mem_insert.mp ((mem_insert.mp mb).resolve_left (mem_erase.mp ml).1)).resolve_left
          (mem_erase.mp (mem_of_mem_erase ml)).1)
    intro l ml
    rw [eq',eq,← union_assoc]
    have a := join1043 (used981 V B w) _ _ 6 (by decide) joint (early l (sub ml)).2.1
    have c := room l (sub ml)
    have count : D.card=A.card-2 := by
      unfold D
      rw [card_erase_of_mem j',card_erase_of_mem mi];omega
    unfold reserve1045 at *
    split_ifs at * <;> omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma funds1046 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A B : Finset (Fin n)) (sep : Disjoint A B)
    (low : ∀ i ∈ A, (V i).card=3) (high : ∀ i ∈ B, 4 ≤ (V i).card) :
    3*(∑ i ∈ B, (V i).card) + 3*A.card < n := by
  let f := fun i => tri944 (V i).card + 8*stage953 4 (V i).card
  have highcost (i) (m : i ∈ B) : 42*(V i).card ≤ f i := by
    have := high i m
    unfold f tri944 stage953
    split_ifs <;> omega
  have l := sum_le_sum highcost
  rw [← mul_sum] at l
  have z : (∑ i ∈ A, f i)=A.card*42 := by
    rw [sum_congr rfl (fun i m => show f i=42 by unfold f;rw [low i m];rfl)]
    simp
  have p := sum_le_sum_of_subset (f:=f) (subset_univ (A ∪ B))
  rw [sum_union sep,z] at p
  have all : (∑ i, f i) < 14*n := by
    have a := budget.2.2.2.2.2.2.1
    have b := budget.2.2.2.2.2.2.2 4 (by decide)
    dsimp only at a b
    unfold f
    rw [sum_add_distrib,← mul_sum]
    omega
  omega

theorem initial1046 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A B : Finset (Fin n)) (sep : Disjoint A B)
    (early : ∀ i ∈ A, early1042 (V i)) (high : ∀ i ∈ B, 4 ≤ (V i).card) :
    ∃ g, placed V (A ∪ B) g := by
  obtain ⟨w,ok⟩ := all1014 V budget B high
  have bound := funds1046 V budget A B sep (fun i m => (early _ m).1) high
  apply earlyPack1045 V A B w ok sep early
  intro i mi
  have e : (used981 V B w).card = ∑ j ∈ B, (V j).card := used_size V B w ok
  have cap : (diffSet (used981 V B w) (V i)).card ≤ ((used981 V B w) ×ˢ (V i)).card :=
    card_image_le
  rw [card_product,e,(early i mi).1] at cap
  unfold reserve1045
  split <;> omega

def first1046 (S : Finset (Fin n)) := 3 ≤ S.card ∧
  (S.card=3 → rigid975 S 6 ∨ polar1024 S)

theorem prefix1046 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (L : Finset (Fin n)) (good : ∀ i ∈ L, first1046 (V i)) :
    ∃ w, placed V L w := by
  classical
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    by_cases p : ∃ t ∈ L, (V t).card=3 ∧ polar1024 (V t)
    · obtain ⟨t,m,ht,h⟩ := p
      have prior (i) (q : i ∈ L.erase t) := good i (mem_of_mem_erase q)
      obtain ⟨w,ok⟩ := ih _ (erase_ssubset m) prior
      have z := polar1041 V budget _ w ok (fun i q => (prior _ q).1) (fun i q => (prior _ q).2)
        t (notMem_erase _ _) ht h
      rwa [insert_erase m] at z
    let A := L.filter fun i => (V i).card=3
    have sub : A ⊆ L := filter_subset _ _
    have early (i) (m : i ∈ A) : early1042 (V i) := by
      obtain ⟨mi,e⟩ := mem_filter.mp m
      have no : ¬polar1024 (V i) := fun h => p ⟨i,mi,e,h⟩
      exact ⟨e,((good _ mi).2 e).resolve_right no,no⟩
    have high (i) (m : i ∈ L \ A) : 4 ≤ (V i).card := by
      obtain ⟨mi,out⟩ := mem_sdiff.mp m
      have a := (good _ mi).1
      have b : (V i).card ≠ 3 := fun e => out (mem_filter.mpr ⟨mi,e⟩)
      omega
    have z := initial1046 V budget A (L \ A) dis1006 early high
    rwa [union_comm,sdiff_union_of_subset sub] at z
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def load1048 (S U T : Finset G) (x : G) :=
  (hit T S x).card * ((hit T U x).card-1)

lemma slack1048 (S U T : Finset G) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T) :
    ∑ x, load1048 S U T x ≤ 5 := by
  have b := slack1031 T U S ht sub
  rw [anchor_count T S (fun x => (hit T U x).card-1)] at b
  have e := (info1032 S U T ht cost).2.2.1
  unfold load1048
  omega

lemma overlap1048 (S U T : Finset G) (ht : T.card=3) (lock : tight S (U \ S) T)
    (exc : exception1027 S U T 3) (size : (diffSet S T).card = 8) :
    ∃ x ∈ cross S (U \ S) T, 2 ≤ (hit T S x).card := by
  let O := U \ S
  by_contra! no
  have b (x : G) :
      share991 (hit T S x).card (hit T O x).card + 3*(if x ∈ cross S O T then 1 else 0) ≤
      6*(if x ∈ diffSet S T then 1 else 0) := by
    have pos := positive966 T S x
    unfold share991
    by_cases h : x ∈ cross S O T
    · have h' : x ∈ diffSet S T := (cross1003.mp h).1
      have m := (positive966 T O x).mpr (in_diff.mpr (cross1003.mp h).2)
      have := no x h
      rw [if_pos h,if_pos h']
      split_ifs <;> omega
    simp only [h,if_false,← pos]
    split_ifs <;> omega
  have count (V : Finset G) : (∑ x, if x ∈ V then 1 else 0 : ℕ) = V.card := by
    rw [← card_filter];simp
  have le := sum_le_sum (s:=univ) (fun x _ => b x)
  rw [sum_add_distrib,← mul_sum,← mul_sum,count,count,size] at le
  have two := (shared1027 S U T ht lock exc.2.1).2.2 exc
  have z : 42 < charge991 S O T := exc.2.2
  unfold charge991 at z
  unfold O at le z
  omega

omit [Fintype G] in
lemma crowd1048 (S U T : Finset G) (ht : T.card=3) (sub : S ⊆ U)
    (x : G) (mx : x ∈ cross S (U \ S) T) (m : 2 ≤ (hit T S x).card) :
    (∀ v ∈ T, v+x ∈ U) ∧ 4 ≤ load1048 S U T x := by
  obtain ⟨_,u,mu,h⟩ := cross1003.mp mx
  have l : insert u (hit T S x) ⊆ hit T U x := by
    refine insert_subset (mem_filter.mpr ⟨mu,by rw [add_comm];exact (mem_sdiff.mp h).1⟩) ?_
    exact fun _ a => mem_filter.mpr ⟨(mem_filter.mp a).1,sub (mem_filter.mp a).2⟩
  have z := card_le_card l
  have n : u ∉ hit T S x := fun p => (mem_sdiff.mp h).2 (by rw [add_comm]; exact (mem_filter.mp p).2)
  rw [card_insert_of_notMem n] at z
  have e : hit T U x = T := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  refine ⟨fun v mv => (mem_filter.mp (show v ∈ hit T U x by rwa [e])).2,?_⟩
  unfold load1048
  rw [e,ht]
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
lemma neighbor1049 (S U T : Finset G) (ht : T.card=3) (x : G)
    (all : ∀ v ∈ T, v+x ∈ U) (m : 2 ≤ (hit T S x).card) (d p q : G)
    (mp : p ∈ T) (mq : q ∈ T) (ne : p ≠ q) (a : p+d ∈ T) (b : q+d ∈ T) :
    1 ≤ load1048 S U T (x+d) := by
  have two : 1 < (hit T U (x+d)).card := by
    refine one_lt_card.mpr ⟨p,mem_filter.mpr ⟨mp,?_⟩,q,mem_filter.mpr ⟨mq,?_⟩,ne⟩
    · rw [show p+(x+d)=p+d+x by abel]; exact all _ a
    · rw [show q+(x+d)=q+d+x by abel]; exact all _ b
  let V : Finset G := {p+d,q+d}
  have z := card_union_add_card_inter V (hit T S x)
  have size : V.card=2 := card_pair (fun e => ne (add_right_cancel e))
  have sub : V ∪ hit T S x ⊆ T := union_subset
    (insert_subset a (singleton_subset_iff.mpr b)) (filter_subset _ _)
  have := card_le_card sub
  obtain ⟨v,mv⟩ := card_pos.mp (by omega : 0 < (V ∩ hit T S x).card)
  obtain ⟨w,l⟩ := mem_inter.mp mv
  have ok := (mem_filter.mp l).2
  have one : 0 < (hit T S (x+d)).card := by
    simp only [V,mem_insert,mem_singleton] at w
    rcases w with r|r
    · exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mp,by rwa [r,add_right_comm,add_assoc] at ok⟩⟩
    · exact card_pos.mpr ⟨q,mem_filter.mpr ⟨mq,by rwa [r,add_right_comm,add_assoc] at ok⟩⟩
  exact Nat.mul_pos one (by omega)

lemma three1049 (S U T : Finset G) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T)
    (x y z : G) (a : y ≠ x) (b : z ≠ x) (c : z ≠ y) :
    load1048 S U T z + load1048 S U T y + load1048 S U T x ≤ 5 := by
  have h := (sum_le_sum_of_subset (f:=load1048 S U T)
    (subset_univ ({z,y,x} : Finset G))).trans (slack1048 S U T ht sub cost)
  rwa [sum_insert (by simp [c,b]),sum_insert (by simp [a]),sum_singleton,← add_assoc] at h

lemma full1049 (S U T : Finset G) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T)
    (y a : G) (line : T={y,y+a,y+a+a}) :
    (diffSet S T).card=S.card*T.card := by
  obtain ⟨lock,exc|exc⟩ := cost
  swap
  · rw [exc.1,ht];exact (shared1027 S U T ht lock exc.2.1).2.1 exc |>.1
  have z := (shared1027 S U T ht lock exc.2.1).2.2 exc
  rw [exc.1,ht]
  rcases z with ⟨_,⟨size,_⟩|⟨size,_⟩⟩
  · exact size
  obtain ⟨x,mx,m⟩ := overlap1048 S U T ht lock exc size
  obtain ⟨all,l⟩ := crowd1048 S U T ht sub x mx m
  have my : y ∈ T := by simp [line]
  have mu : y+a ∈ T := by simp [line]
  have mv : y+a+a ∈ T := by simp [line]
  have nz : a ≠ 0 := by
    intro h
    simp [line,h] at ht
  have ne : -a ≠ a := by
    intro h
    have e : y+a+a=y := by rw [add_assoc,neg_eq_iff_add_eq_zero.mp h,add_zero]
    rw [line,e,insert_comm y (y+a),insert_eq_of_mem (mem_singleton_self y)] at ht
    have q := card_insert_le (y+a) ({y} : Finset G)
    rw [card_singleton] at q
    omega
  have u := neighbor1049 S U T ht x all m a y (y+a) my mu (Ne.symm (by simpa using nz)) mu mv
  have v := neighbor1049 S U T ht x all m (-a) (y+a) (y+a+a) mu mv (Ne.symm (by simpa using nz))
    (by simpa using my) (by simpa using mu)
  have b := three1049 S U T ht sub ⟨lock,.inl exc⟩ x (x+a) (x+ -a) (by simpa using nz)
    (by simpa using nz) (fun e => ne (add_left_cancel e))
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def face1050 (S O T : Finset G) (v : G) := (S.filter fun s => s-v ∈ cross S O T).card

lemma faces1050 (S O T : Finset G) (full : (diffSet S T).card=S.card*T.card)
    (ht : T.card=3) (y a : G) (line : T={y,y+a,y+a+a}) :
    face1050 S O T y + face1050 S O T (y+a) + face1050 S O T (y+a+a) ≤
      (cross S O T).card := by
  let V := fun t => (S.filter fun s => s-t ∈ cross S O T).image (fun s => s-t)
  have size (t) : (V t).card = face1050 S O T t :=
    card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have sep : Set.PairwiseDisjoint (T : Set G) V := by
    intro u mu v mv ne
    apply disjoint_left.mpr
    intro x h g
    obtain ⟨s,m,rfl⟩ := mem_image.mp h
    obtain ⟨r,p,e⟩ := mem_image.mp g
    exact ne (separate1022 S T full (s-u) u mu v mv
      (by rw [sub_add_cancel]; exact (mem_filter.mp m).1)
      (by rw [← e,sub_add_cancel];exact (mem_filter.mp p).1))
  have sub : T.biUnion V ⊆ cross S O T := by
    intro x h
    obtain ⟨t,_,p⟩ := mem_biUnion.mp h
    obtain ⟨s,m,rfl⟩ := mem_image.mp p
    exact (mem_filter.mp m).2
  have b := card_le_card sub
  have ne : y ∉ ({y+a,y+a+a} : Finset G) := by
    intro h
    rw [line,insert_eq_of_mem h] at ht
    have := card_insert_le (y+a) ({y+a+a} : Finset G)
    rw [card_singleton] at this
    omega
  have q : y+a ∉ ({y+a+a} : Finset G) := by
    intro h
    rw [line,insert_eq_of_mem h] at ht
    have := card_insert_le y ({y+a+a} : Finset G)
    rw [card_singleton] at this
    omega
  rw [card_biUnion sep,line,sum_insert ne,sum_insert q,sum_singleton,← add_assoc] at b
  simpa only [size,line] using b

lemma clean1050 (S O T : Finset G) (v : G) (mv : v ∈ T)
    (h : face1050 S O T v=0) (u) (mu : u ∈ T) : u-v ∈ shifts S O T := by
  apply clean_shifts mv _ u mu
  intro s ms p
  have z : 0 < face1050 S O T v := card_pos.mpr ⟨s,mem_filter.mpr ⟨ms,p⟩⟩
  omega

lemma endpoints1050 (S O T : Finset G) (full : (diffSet S T).card=S.card*T.card)
    (ht : T.card=3) (lock : tight S O T) (y a : G) (line : T={y,y+a,y+a+a})
    (v : G) (mv : v ∈ T) (f : y-v-a ∈ shifts S O T) :
    (ends998 S (3 • a) 0).card ≤ face1050 S O T v := by
  have ne : y ∉ ({y+a,y+a+a} : Finset G) := by
    intro h
    rw [line,insert_eq_of_mem h] at ht
    have := card_insert_le (y+a) ({y+a+a} : Finset G)
    rw [card_singleton] at this
    omega
  simp only [mem_insert,mem_singleton,not_or] at ne
  apply card_le_card
  intro s m
  obtain ⟨ms,out,_⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨ms,?_⟩
  by_contra no
  have d : s-v ∈ diffSet S T := in_diff.mpr ⟨v,mv,by simpa using ms⟩
  have p : s-v ∈ privateShifts S O T :=
    mem_sdiff.mpr ⟨d,fun h => no (cross1003.mpr ⟨d,in_diff.mp h⟩)⟩
  have e : s-y+a ∈ diffSet S T := private_minus_shifts lock
    (in_diff.mpr ⟨_,f,by rwa [show s-y+a+(y-v-a)=s-v by abel]⟩)
  obtain ⟨w,mw,z⟩ := in_diff.mp e
  have different (u) (mu : u ∈ T) (r : s-y+u ∈ S) : y=u :=
    separate1022 S T full _ y (by simp [line]) u mu (by simpa using ms) r
  simp only [line,mem_insert,mem_singleton] at mw
  rcases mw with g|g|g
  · rw [g,show s-y+a+y=s-y+(y+a) by abel] at z
    exact ne.1 (different _ (by simp [line]) z)
  · rw [g,show s-y+a+(y+a)=s-y+(y+a+a) by abel] at z
    exact ne.2 (different _ (by simp [line]) z)
  exact out (by rwa [g,show s-y+a+(y+a+a)=s+3 • a by abel] at z)
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
lemma axis1051 (S O T : Finset G) (full : (diffSet S T).card=S.card*T.card)
    (ht : T.card=3) (lock : tight S O T) (y a : G) (line : T={y,y+a,y+a+a})
    (many : 1 < (ends998 S (3 • a) 0).card) :
    (-a ∈ shifts S O T → 2 ≤ face1050 S O T y) ∧
    (-(a+a) ∈ shifts S O T → 2 ≤ face1050 S O T (y+a)) := by
  constructor
  · intro h
    exact many.trans_le (endpoints1050 S O T full ht lock y a line y (by simp [line])
      (by simpa using h))
  intro h
  exact many.trans_le (endpoints1050 S O T full ht lock y a line (y+a) (by simp [line])
    (by rwa [show y-(y+a)-a= -(a+a) by abel]))

theorem chain1051 (S U T : Finset G) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T)
    (y a : G) (line : T={y,y+a,y+a+a}) :
    (ends998 S (3 • a) 0).card ≤ 1 := by
  let O := U \ S
  have full := full1049 S U T ht sub cost y a line
  have small : (cross S O T).card ≤ 3 := by
    rcases cost with ⟨lock,c|c⟩
    · have h := (shared1027 S U T ht lock c.2.1).2.2 c
      unfold O;omega
    have e := (shared1027 S U T ht lock c.2.1).2.1 c
    unfold O;omega
  have lim := (faces1050 S O T full ht y a line).trans small
  by_contra! many
  obtain ⟨l,m⟩ := axis1051 S O T full ht cost.1 y a line many
  have rev : T={y+a+a,y+a+a+ -a,y+a+a+ -a+ -a} := by
    simp only [← sub_eq_add_neg,add_sub_cancel_right,line]
    ext x; simp only [mem_insert,mem_singleton,or_comm,or_assoc]
  have z := turn1000 S (3 • a) 0 (by simp) (fun _ _ _ => rfl)
  rw [← smul_neg] at z
  obtain ⟨r,n⟩ := axis1051 S O T full ht cost.1 (y+a+a) (-a) rev (many.trans_le z)
  rw [neg_neg] at r
  rw [show -(-a+ -a)=a+a by abel,show y+a+a+ -a=y+a by abel] at n
  have A : y ∈ T := by simp [line]
  have B : y+a ∈ T := by simp [line]
  have C : y+a+a ∈ T := by simp [line]
  have lo : face1050 S O T y ≠ 0 := by
    intro e
    have p := r (by rw [show a=y+a-y by abel];exact clean1050 _ _ _ _ A e _ B)
    have q := n (by rw [show a+a=y+a+a-y by abel];exact clean1050 _ _ _ _ A e _ C)
    omega
  have mid : face1050 S O T (y+a) ≠ 0 := by
    intro e
    have p := l (by rw [show -a=y-(y+a) by abel];exact clean1050 _ _ _ _ B e _ A)
    have q := r (by rw [show a=y+a+a-(y+a) by abel];exact clean1050 _ _ _ _ B e _ C)
    omega
  have hi : face1050 S O T (y+a+a) ≠ 0 := by
    intro e
    have p := l (by rw [show -a=y+a-(y+a+a) by abel];exact clean1050 _ _ _ _ C e _ B)
    have q := m (by rw [show -(a+a)=y-(y+a+a) by abel];exact clean1050 _ _ _ _ C e _ A)
    omega
  obtain ⟨t,mt,u,mu,ne,f⟩ := free1031 T U S ht sub (info1032 S U T ht cost).2.2.1
  have k : u-t ∈ shifts S O T := allow1032 (in_diff.mpr ⟨t,mt,by simpa using mu⟩)
    (fun s ms h => f _ ms (mem_sdiff.mp h).1)
  have opts : u-t= -a ∨ u-t= -(a+a) ∨ u-t=a ∨ u-t=a+a := by
    simp only [line,mem_insert,mem_singleton] at mt mu
    rcases mt with e|e|e <;> rcases mu with g|g|g <;> rw [e,g]
    · exact (ne (g.trans e.symm)).elim
    · right;right;left;abel
    · right;right;right;abel
    · left;abel
    · exact (ne (g.trans e.symm)).elim
    · right;right;left;abel
    · right;left;abel
    · left;abel
    · exact (ne (g.trans e.symm)).elim
  rcases opts with w|w|w|w <;> rw [w] at k
  · have := l k;omega
  · have := m k;omega
  · have := r k;omega
  · have := n k;omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma destination1052 (U K : Finset (Fin n)) (nine : K.card=9) (room : 7*U.card+21 ≤ 3*n)
    (low : ∀ x, 3 ≤ (hit K U x).card) (c r : Fin n) :
    ∃ x, x-c ∉ K ∧ (hit K U x).card=3 ∧ (hit K U (x+(r-c))).card ≤ 5 := by
  let f := fun x => (hit K U x).card
  let heavy := fun x => if 6 ≤ f x then 1 else 0
  by_contra! h
  have point (x) : 4+heavy x ≤ f x+heavy (x+(r-c))+(if x-c ∈ K then 1 else 0) := by
    have l : 3 ≤ f x := low x
    have p : x-c ∉ K → f x=3 → 5 < f (x+(r-c)) := h x
    unfold heavy
    by_cases q : x-c ∈ K
    · rw [if_pos q];split_ifs <;> omega
    have := p q
    rw [if_neg q];split_ifs <;> omega
  have mass : (∑ x, f x)=U.card*9 := by
    simpa [f,mul_comm,nine] using (anchor_count K U fun _ => 1).symm
  have edge : (∑ x, if x-c ∈ K then 1 else 0 : ℕ) = 9 := by
    have e : (univ.filter fun x => x-c ∈ K)=shift K (-c) := by
      ext x; simp [sub_eq_add_neg]
    rw [← card_filter,e,shift_size,nine]
  have eq : ∑ x, heavy (x+(r-c))=∑ x, heavy x :=
    Equiv.sum_comp (Equiv.addRight (r-c)) heavy
  have b := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    sum_add_distrib,sum_add_distrib,mass,eq,edge] at b
  omega

lemma nine1052 (U T : Finset (Fin n)) (ht : T.card=3) (y a : Fin n)
    (line : T={y,y+a,y+a+a}) (k : 9 • a=0) (nine : (kernel974 n 9).card=9)
    (fail : ∀ x, x ∈ diffSet U T) (x : Fin n) :
    let V := hit (kernel974 n 9) U x
    3 ≤ V.card ∧ (V.card=3 → ∀ v ∈ V, v+3 • a ∈ V) := by
  let K := kernel974 n 9
  let V := hit K U x
  have move (v) (mv : v ∈ K) : v+a ∈ K :=
    mem_filter.mpr ⟨mem_univ _,by rw [smul_add,(mem_filter.mp mv).2,k,add_zero]⟩
  have all (v) (mv : v ∈ K) : v ∈ V ∨ v+a ∈ V ∨ v+a+a ∈ V := by
    obtain ⟨t,mt,p⟩ := in_diff.mp (fail (v+x-y))
    simp only [line,mem_insert,mem_singleton] at mt
    rcases mt with e|e|e
    · exact .inl (mem_filter.mpr ⟨mv,by rwa [e,sub_add_cancel] at p⟩)
    · exact .inr (.inl (mem_filter.mpr ⟨move _ mv,by
        rwa [e,show v+x-y+(y+a)=v+a+x by abel] at p⟩))
    exact .inr (.inr (mem_filter.mpr ⟨move _ (move _ mv),by
      rwa [e,show v+x-y+(y+a+a)=v+a+a+x by abel] at p⟩))
  have sub : shift K y ⊆ diffSet V T := by
    intro z mz
    obtain ⟨v,mv,rfl⟩ := mem_image.mp mz
    apply in_diff.mpr
    rcases all v mv with e|e|e
    · exact ⟨y,by simp [line],by simpa using e⟩
    · exact ⟨y+a,by simp [line],by rwa [show v-y+(y+a)=v+a by abel]⟩
    exact ⟨y+a+a,by simp [line],by rwa [show v-y+(y+a+a)=v+a+a by abel]⟩
  have l := card_le_card sub
  rw [shift_size,show K.card=9 from nine] at l
  have p : (diffSet V T).card ≤ V.card*T.card := card_image_le.trans (card_product _ _).le
  change 3 ≤ V.card ∧ (V.card=3 → ∀ v ∈ V, v+3 • a ∈ V)
  rw [ht] at p
  refine ⟨by omega,?_⟩
  intro size v mv
  have eq : (diffSet V T).card=V.card*T.card := by rw [ht];omega
  have z : a ≠ 0 := by intro e;simp [line,e] at ht
  have f := separate1022 V T eq (v-y) y (by simp [line])
  have w : y ≠ y+a+a := by
    intro e
    rw [line,← e,insert_comm y (y+a),insert_eq_of_mem (mem_singleton_self y)] at ht
    have q := card_insert_le (y+a) ({y} : Finset (Fin n))
    rw [card_singleton] at q
    omega
  rcases all (v+a) (move _ (mem_filter.mp mv).1) with r|r|r
  · have j := f (y+a) (by simp [line]) (by simpa using mv) (by rwa [show v-y+(y+a)=v+a by abel])
    exact (z (by simpa using j.symm)).elim
  · exact (w (f _ (by simp [line]) (by simpa using mv)
      (by rwa [show v-y+(y+a+a)=v+a+a by abel]))).elim
  rwa [show v+3 • a=v+a+a+a by abel]
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma run1053 (C : Finset G) (d : G) (a : d ≠ 0) (b : 2 • d ≠ 0)
    (cycle : ∀ s ∈ C, s+d ∈ C) (x) (mx : x ∈ C) :
    {x,x+d,x+d+d} ⊆ C ∧ ({x,x+d,x+d+d} : Finset G).card=3 := by
  have p := cycle x mx
  have m : x ≠ x+d := Ne.symm (by simpa using a)
  have w : x ≠ x+d+d := Ne.symm (by rw [add_assoc];simpa [two_smul] using b)
  have v : x+d ≠ x+d+d := Ne.symm (by simpa using a)
  exact ⟨insert_subset mx (insert_subset p (singleton_subset_iff.mpr (cycle _ p))),
    by simp [m,w,v]⟩

lemma rigid1053 (C : Finset G) (size : C.card=3) (d : G) (a : d ≠ 0) (b : 2 • d ≠ 0)
    (cycle : ∀ s ∈ C, s+d ∈ C) : rigid975 C 3 := by
  have z := torsion974 C d cycle
  rw [size] at z
  intro u mu x mx
  obtain ⟨p,q⟩ := run1053 C d a b cycle x mx
  have eq := eq_of_subset_of_card_le p (by rw [size,q])
  rw [← eq,mem_insert,mem_insert,mem_singleton] at mu
  rcases mu with r|r|r
  · rw [r,sub_self,smul_zero]
  · rw [r,add_sub_cancel_left,z]
  rw [r,add_assoc,add_sub_cancel_left,smul_add,z,add_zero]

lemma line1053 (T : Finset G) (y a : G) (line : T={y,y+a,y+a+a})
    (q : ℕ) (h : q • a=0) : rigid975 T q := by
  have v (x) (m : x ∈ T) : q • x = q • y := by
    simp only [line,mem_insert,mem_singleton] at m
    rcases m with e|e|e <;> simp only [e,smul_add,h,add_zero]
  intro x mx z mz
  rw [smul_sub,v _ mx,v _ mz,sub_self]

lemma many1053 (S T : Finset G) (full : (diffSet S T).card=S.card*T.card)
    (C : Finset G) (sub : C ⊆ S) : (diffSet C T).card=C.card*T.card := by
  have h := card_image_iff.mp
    (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product])
  have q : C ×ˢ T ⊆ S ×ˢ T := product_subset_product sub (Finset.Subset.refl _)
  rw [← card_product]
  apply card_image_of_injOn
  intro x hx b hb e
  exact h (q hx) (q hb) e
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma times1054 {G : Type*} [AddCommGroup G] {x : G} (h : 3 • x=0) :
    9 • x=0 := by rw [show 9=3*3 by decide,mul_smul,h,smul_zero]

lemma size1054 (D : Finset (Fin n)) (size : D.card=9) (r : rigid975 D 9) :
    (kernel974 n 9).card=9 := by
  obtain ⟨x,m⟩ := card_pos.mp (by omega : 0 < D.card)
  have p : shift D x ⊆ kernel974 n 9 := by
    intro z mz
    obtain ⟨v,mv,rfl⟩ := mem_image.mp mz
    exact mem_filter.mpr ⟨mem_univ _,r _ mv _ m⟩
  have b := card_le_card p
  rw [shift_size,size] at b
  exact le_antisymm (small974 _ (by decide)) b

lemma choose1054 (U C : Finset (Fin n)) (c r x : Fin n)
    (nine : (kernel974 n 9).card=9) (outside : x-c ∉ kernel974 n 9)
    (rigid : rigid975 C 3) (mc : c ∈ C)
    (three : (hit (kernel974 n 9) U x).card=3)
    (period : rigid975 (hit (kernel974 n 9) U x) 3)
    (five : (hit (kernel974 n 9) U (x+(r-c))).card ≤ 5) :
    ∃ e : Fin n, 9 • e ≠ 0 ∧ r+e ∉ U ∧ ∀ s ∈ C, s+e ∉ U := by
  let K := kernel974 n 9
  let V := hit K U x
  let W := hit K U (x+(r-c))
  have small : (V ∪ W).card < K.card := (card_union_le V W).trans_lt
    (by change V.card=3 at three;change W.card ≤ 5 at five;change K.card=9 at nine;omega)
  obtain ⟨z,mz,w⟩ := exists_mem_notMem_of_card_lt_card small
  have p : 9 • z=0 := (mem_filter.mp mz).2
  refine ⟨x-c+z,?_,?_,?_⟩
  · intro e
    rw [smul_add,p,add_zero] at e
    exact outside (mem_filter.mpr ⟨mem_univ _,e⟩)
  · intro h
    exact w (mem_union_right _ (mem_filter.mpr ⟨mz,by
      rwa [show z+(x+(r-c))=r+(x-c+z) by abel]⟩))
  intro s ms h
  have b : s-c+z ∈ V := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [smul_add,times1054 (rigid _ ms _ mc),p,zero_add]
    rwa [show s-c+z+x=s+(x-c+z) by abel]
  apply w
  apply mem_union_left
  apply filled975 period three b
  rw [show z-(s-c+z)=c-s by abel]
  exact rigid _ mc _ ms

lemma locked1054 (U S C T : Finset (Fin n)) (ht : T.card=3) (r e : Fin n)
    (shape : S=insert r C) (rigid : rigid975 C 3) (rt : rigid975 T 9)
    (lock : tight S (U \ S) T) (large : 7 ≤ (privateShifts S (U \ S) T).card)
    (outside : 9 • e ≠ 0) (single : r+e ∉ U) (rest : ∀ s ∈ C, s+e ∉ U)
    : False := by
  let P := privateShifts S (U \ S) T
  have f (s) (m : s ∈ S) : s+e ∉ U \ S := by
    rw [shape,mem_insert] at m
    rintro h
    rcases m with g|g
    · exact single (by rw [g] at h;exact (mem_sdiff.mp h).1)
    exact rest s g (mem_sdiff.mp h).1
  have sub : P ⊆ diffSet ({r+e} : Finset (Fin n)) T ∪ diffSet ({r} : Finset (Fin n)) T := by
    intro x mx
    obtain ⟨u,mu,m⟩ := in_diff.mp (mem_sdiff.mp mx).1
    rw [shape,mem_insert] at m
    rcases m with d|d
    · exact mem_union_right _ (in_diff.mpr ⟨u,mu,mem_singleton.mpr d⟩)
    obtain ⟨v,mv,s,ms,h⟩ := lock e f x (fun w mw a =>
      (mem_sdiff.mp mx).2 (in_diff.mpr ⟨w,mw,a⟩))
    rw [shape,mem_insert] at ms
    rcases ms with g|g
    · exact mem_union_left _ (in_diff.mpr ⟨v,mv,mem_singleton.mpr (by rw [h,g])⟩)
    apply False.elim
    apply outside
    rw [show e=(x+u-s)+(v-u) by rw [show x+u-s+(v-u)=x+v-s by abel,h,add_sub_cancel_left],
      smul_add,times1054 (rigid _ d _ g),rt v mv u mu,add_zero]
  have z (y : Fin n) : (diffSet ({y} : Finset (Fin n)) T).card ≤ 3 := by
    refine card_image_le.trans ?_
    rw [card_product,ht,card_singleton]
  have b := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (z _) (z _)))
  change 7 ≤ P.card at large
  omega
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma long1055 (S : Finset G) (d : G) (le : (ends998 S d 0).card ≤ 1) (k : ℕ)
    (room : k < S.card) : ∃ x ∈ S, ∀ j : ℕ, j ≤ k → x+j • d ∈ S := by
  let V := fun i : ℕ => S.filter fun x => ∀ j ∈ range (i+1), x+j • d ∈ S
  have inside (i) : V i ⊆ S := filter_subset _ _
  have bound (i : ℕ) : S.card ≤ (V i).card + i := by
    induction i with
    | zero =>
      have eq : V 0=S := by
        apply filter_true_of_mem
        intro x m j h
        have z : j=0 := by have := mem_range.mp h;omega
        simpa [z] using m
      rw [eq,add_zero]
    | succ i ih =>
      have loss : (V i \ V (i+1)).card ≤ (ends998 S d 0).card := by
        refine card_le_card_of_injOn (fun x => x+i • d) ?_ (fun _ _ _ _ e => add_right_cancel e)
        intro x m
        obtain ⟨p,q⟩ := mem_sdiff.mp m
        obtain ⟨r,h⟩ := mem_filter.mp p
        have out : x+i • d+d ∉ S := by
          intro w
          apply q
          refine mem_filter.mpr ⟨r,?_⟩
          intro j mj
          have := mem_range.mp mj
          by_cases b : j=i+1
          · rwa [b,add_smul,one_smul,← add_assoc]
          exact h j (mem_range.mpr (by omega))
        exact mem_filter.mpr ⟨h i (mem_range.mpr (by omega)),out,by simpa using out⟩
      have z := card_le_card (show V i ⊆ V i \ V (i+1) ∪ V (i+1) by
        intro x m
        by_cases p : x ∈ V (i+1)
        · exact mem_union_right _ p
        exact mem_union_left _ (mem_sdiff.mpr ⟨m,p⟩))
      have := card_union_le (V i \ V (i+1)) (V (i+1))
      omega
  have := bound k
  obtain ⟨x,m⟩ := card_pos.mp (by omega : 0 < (V k).card)
  exact ⟨x,inside _ m,fun j h => (mem_filter.mp m).2 j (mem_range.mpr (by omega))⟩

lemma shape1055 (S : Finset G) (d : G) (a : d ≠ 0) (b : 2 • d ≠ 0)
    (le : (ends998 S d 0).card ≤ 1) (low : 3 ≤ S.card) (hi : S.card ≤ 4) :
    (∃ x, S = if S.card=3 then {x,x+d,x+d+d} else {x,x+d,x+d+d,x+d+d+d}) ∨
    (S.card=4 ∧ 3 • d=0 ∧ ∃ x r, S=insert r {x,x+d,x+d+d}) := by
  obtain ⟨x,m,all⟩ := long1055 S d le (S.card-1) (by omega)
  have f : x+d ∈ S := by simpa using all 1 (by omega)
  have g : x+d+d ∈ S := by simpa only [two_smul,← add_assoc] using all 2 (by omega)
  have sub : ({x,x+d,x+d+d} : Finset G) ⊆ S :=
    insert_subset m (insert_subset f (singleton_subset_iff.mpr g))
  have p : x ≠ x+d := Ne.symm (by simpa using a)
  have q : x ≠ x+d+d := Ne.symm (by rw [add_assoc];simpa [two_smul] using b)
  have u : x+d ≠ x+d+d := Ne.symm (by simpa using a)
  have size : ({x,x+d,x+d+d} : Finset G).card=3 := by simp [p,q,u]
  by_cases three : S.card=3
  · exact .inl ⟨x,by rw [if_pos three]; exact (eq_of_subset_of_card_le sub (by omega)).symm⟩
  have four : S.card=4 := by omega
  by_cases small : 3 • d=0
  · obtain ⟨r,mr,nr⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x,x+d,x+d+d} : Finset G).card < S.card by omega)
    exact .inr ⟨four,small,x,r,(eq_of_subset_of_card_le (insert_subset mr sub)
      (by rw [card_insert_of_notMem nr,size,four])).symm⟩
  have j : x+d+d+d ∈ S := by rw [show x+d+d+d=x+3 • d by abel]; exact all 3 (by omega)
  have w : x ≠ x+d+d+d := Ne.symm (by rw [show x+d+d+d=x+3 • d by abel];simpa using small)
  have r : x+d ≠ x+d+d+d := Ne.symm (by rw [add_assoc (x+d)];simpa [two_smul] using b)
  have t : x+d+d ≠ x+d+d+d := Ne.symm (by simpa using a)
  refine .inl ⟨x,?_⟩
  rw [if_neg three]
  exact (eq_of_subset_of_card_le
    (insert_subset m (insert_subset f (insert_subset g (singleton_subset_iff.mpr j))))
    (by simp [four,p,q,u,w,r,t])).symm
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def ap1056 (T : Finset (Fin n)) := ∃ y a, T={y,y+a,y+a+a}

theorem form1056 (S U T : Finset (Fin n)) (ht : T.card=3) (far : ¬rigid975 T 6)
    (y a : Fin n) (line : T={y,y+a,y+a+a})
    (fail : ∀ x, x ∈ diffSet U T) (room : 7*U.card+21 ≤ 3*n)
    (sub : S ⊆ U) (cost : over1032 S U T) :
    ∃ x, let d := 3 • a
         S = if S.card=3 then {x,x+d,x+d+d} else {x,x+d,x+d+d,x+d+d+d} := by
  let d := 3 • a
  have b : 2 • d ≠ 0 := by
    intro w
    unfold d at w
    rw [← mul_smul] at w
    exact far (line1053 T y a line 6 w)
  have z : d ≠ 0 := fun e => b (by rw [e,smul_zero])
  obtain ⟨lo,hi,_,large⟩ := info1032 S U T ht cost
  rcases shape1055 S d z b (chain1051 S U T ht sub cost y a line) lo hi
    with h|⟨size,q,c,r,shape⟩
  · exact h
  exfalso
  let C : Finset (Fin n) := {c,c+d,c+d+d}
  have eq : S=insert r C := shape
  have mc : c ∈ C := by simp [C]
  have cycle (s) (m : s ∈ C) : s+d ∈ C := by
    simp only [C,mem_insert,mem_singleton] at m
    rcases m with e|e|e
    · simp [C,e]
    · simp [C,e]
    · rw [e,show c+d+d+d=c+3 • d by abel,q,add_zero];exact mc
  have cs : C.card=3 := (run1053 C d z b cycle c mc).2
  have rc := rigid1053 C cs d z b cycle
  have k : 9 • a=0 := by unfold d at q;rw [← mul_smul] at q;exact q
  have rt := line1053 T y a line 9 k
  have full := many1053 _ _ (full1049 S U T ht sub cost y a line) C
    (by rw [eq];exact subset_insert _ _)
  rw [cs,ht] at full
  have nine := size1054 _ full (diff975 (fun u m v p => times1054 (rc u m v p)) rt)
  have localInfo := nine1052 U T ht y a line k nine fail
  obtain ⟨x,out,three,five⟩ := destination1052 U _ nine room (fun w => (localInfo w).1) c r
  have period := rigid1053 _ three d z b ((localInfo x).2 three)
  obtain ⟨e,ne,one,rest⟩ := choose1054 U C c r x nine out rc mc three period five
  exact locked1054 U S C T ht r e eq rc rt cost.1 (by omega) ne one rest

lemma distinct1056 (S R T U : Finset (Fin n)) (ht : T.card=3) (far : ¬rigid975 T 6)
    (ap : ap1056 T) (fail : ∀ x, x ∈ diffSet U T) (room : 7*U.card+21 ≤ 3*n)
    (sub : S ⊆ U) (sub' : R ⊆ U) (cost : over1032 S U T) (cost' : over1032 R U T)
    (same : S.card=R.card) (dis : Disjoint S R) : False := by
  obtain ⟨y,a,line⟩ := ap
  obtain ⟨x,f⟩ := form1056 S U T ht far y a line fail room sub cost
  obtain ⟨w,g⟩ := form1056 R U T ht far y a line fail room sub' cost'
  dsimp only at f g
  rw [same] at f
  apply avoid1032 S R T U ht cost cost' sub' dis (w-x)
  intro z mz
  rw [f] at mz
  rw [g]
  by_cases e : R.card=3
  · rw [if_pos e,mem_insert,mem_insert,mem_singleton] at mz ⊢
    rcases mz with h|h|h <;> rw [h]
    · left;abel
    · right;left;abel
    · right;right;abel
  rw [if_neg e,mem_insert,mem_insert,mem_insert,mem_singleton] at mz ⊢
  rcases mz with h|h|h|h <;> rw [h]
  · left;abel
  · right;left;abel
  · right;right;left;abel
  · right;right;right;abel
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem insert1057 (A : Finset I) (R : I → Finset (Fin n)) (U T : Finset (Fin n))
    (ht : T.card=3) (far : ¬rigid975 T 6) (ap : ap1056 T)
    (size : ∀ i ∈ A, 3 ≤ (R i).card)
    (sub : ∀ i ∈ A, R i ⊆ U) (cover : U ⊆ A.biUnion R)
    (dis : Set.PairwiseDisjoint (A : Set I) R)
    (fail : ∀ x, x ∈ diffSet U T) (locked : ∀ i ∈ A, tight (R i) (U \ R i) T)
    (room : (∑ i ∈ A, tri944 (R i).card) + 42 < 6*n) : False := by
  have cap : 7*U.card+21 ≤ 3*n := by
    have le := (card_le_card cover).trans card_biUnion_le
    have c := sum_le_sum (s:=A) (f:=fun i => 14*(R i).card) (g:=fun i => tri944 (R i).card)
      (by intro i m;have := size i m;unfold tri944;split_ifs <;> omega)
    rw [← mul_sum] at c
    omega
  have one (D : Finset I) (da : D ⊆ A) (k : ℕ) (kind : k=3 ∨ k=4)
      (bad : ∀ i ∈ D, exception1027 (R i) U T k) : D.card ≤ 1 := by
    have priorCost (i) (m : i ∈ D) : over1032 (R i) U T := by
      refine ⟨locked i (da m),?_⟩
      rcases kind with rfl|rfl
      · exact .inl (bad i m)
      · exact .inr (bad i m)
    apply card_le_one.mpr
    intro i p j q
    by_contra ne
    exact distinct1056 _ _ _ _ ht far ap fail cap (sub i (da p)) (sub j (da q))
      (priorCost i p) (priorCost j q) ((bad i p).1.trans (bad j q).1.symm) (dis (da p) (da q) ne)
  obtain ⟨D,da,E,ea,large,d,e⟩ :=
    obstruction1029 A R U T ht (.inl far) size sub cover dis fail locked room
  have l := one D da 3 (.inl rfl) d
  have r := one E ea 4 (.inr rfl) e
  omega

def middle1057 (n : ℕ) [NeZero n] : Prop :=
  ∀ V : Fin n → Finset (Fin n), budget953 (fun x => (V x).card) →
    ∀ A : Finset (Fin n), (∀ i ∈ A, 3 ≤ (V i).card ∧
      ((V i).card=3 → rigid975 (V i) 6 ∨ ¬ap1056 (V i))) → ∃ w, placed V A w

theorem layer1057 (m : middle1057 n) : layer983 n 3 := by
  classical
  intro V _ budget _
  suffices ∀ L : Finset (Fin n), (∀ i ∈ L, 3 ≤ (V i).card) → ∃ w, placed V L w from
    this _ fun i mi => (mem_filter.mp mi).2
  intro L
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    intro big
    by_cases h : ∃ t ∈ L, (V t).card=3 ∧ ¬rigid975 (V t) 6 ∧ ap1056 (V t)
    swap
    · refine m V budget L fun i mi => ⟨big _ mi,fun e => ?_⟩
      by_cases r : rigid975 (V i) 6
      · exact .inl r
      exact .inr (fun ap => h ⟨i,mi,e,r,ap⟩)
    obtain ⟨t,mt,ht,far,ap⟩ := h
    let A := L.erase t
    obtain ⟨w,ok⟩ := ih A (erase_ssubset mt) (fun _ q => big _ (mem_of_mem_erase q))
    by_contra no
    have z : ¬∃ g, placed V (insert t A) g := by rwa [show A=L.erase t from rfl,insert_erase mt]
    obtain ⟨fail,locked⟩ := stuck981 V A w ok t z
    let R := fun i => shift (V i) (w i)
    have eq (i) : (R i).card = (V i).card := shift_size _ _
    refine insert1057 A R (used981 V A w) (V t) ht far ap
      (fun i mi => by rw [eq];exact big _ (mem_of_mem_erase mi))
      (fun i mi x p => mem_biUnion.mpr ⟨i,mi,p⟩) (fun _ p => p) (fun _ p _ q => ok _ p _ q)
      fail locked ?_
    have l := (sum_le_sum_of_subset (subset_univ (insert t A)) :
      ∑ i ∈ insert t A, tri944 (V i).card ≤ ∑ i, tri944 (V i).card)
    rw [sum_insert (show t ∉ A from notMem_erase _ _),ht,show tri944 3=42 by rfl,add_comm] at l
    simp only [eq]
    exact l.trans_lt budget.2.2.2.2.2.2.1
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def hard1058 (T : Finset (Fin n)) :=
  T.card=3 ∧ ¬rigid975 T 6 ∧ ¬polar1024 T ∧ ¬ap1056 T

lemma keep1058 (T : Finset (Fin n)) (d : Fin n) (no : ¬ap1056 T) : ¬ap1056 (shift T d) := by
  rintro ⟨y,a,e⟩
  apply no
  refine ⟨y+d,a,?_⟩
  ext x
  have eq : x-d ∈ shift T d ↔ x ∈ T := by simp
  rw [← eq,e,mem_insert,mem_insert,mem_singleton,mem_insert,mem_insert,mem_singleton,
    sub_eq_iff_eq_add,sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_right_comm y a d,
    show y+a+a+d=y+d+a+a by abel]

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def safe1063 (S O T : Finset G) := S \ (dirt993 S O T).image Prod.fst

omit [Fintype G] in
lemma core1063 (S O T : Finset G) (full : (diffSet S T).card=S.card*T.card) :
    S.card ≤ (safe1063 S O T).card+(cross S O T).card := by
  let D := dirt993 S O T
  have k := card_image_iff.mp
    (show (diffSet S T).card = (S ×ˢ T).card by rw [full,card_product])
  have d : D.card ≤ (cross S O T).card :=
    card_le_card_of_injOn (fun p => p.1-p.2) (fun _ m => (mem_filter.mp m).2)
      (fun _ m _ n h => k (mem_filter.mp m).1 (mem_filter.mp n).1 h)
  have sub : D.image Prod.fst ⊆ S := by
    intro x h
    obtain ⟨p,m,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (mem_filter.mp m).1).1
  have eq : (safe1063 S O T).card+(D.image Prod.fst).card=S.card :=
    card_sdiff_add_card_eq_card sub
  have l : (D.image Prod.fst).card ≤ D.card := card_image_le
  omega

lemma force1063 (S O T : Finset G) (lock : tight S O T)
    (t : G) (mt : t ∈ clean962 S O T) (s : G) (m : s ∈ safe1063 S O T)
    (u : G) (mu : u ∈ T) (v : G) (mv : v ∈ T) :
    s-u-(v-t) ∈ diffSet S T := by
  obtain ⟨ms,no⟩ := mem_sdiff.mp m
  have x : s-u ∈ diffSet S T := in_diff.mpr ⟨u,mu,by simpa using ms⟩
  have p : s-u ∈ privateShifts S O T := by
    refine mem_sdiff.mpr ⟨x,fun h => no (mem_image.mpr ⟨(s,u),?_,rfl⟩)⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ms,mu⟩,cross1003.mpr ⟨x,in_diff.mp h⟩⟩
  obtain ⟨a,c⟩ := mem_filter.mp mt
  exact private_minus_shifts lock (in_diff.mpr ⟨_,clean_shifts a c _ mv,by simpa using p⟩)

lemma shape1063 (S O T : Finset G) (lock : tight S O T)
    (full : (diffSet S T).card=S.card*T.card)
    (t u v : G) (mt : t ∈ clean962 S O T) (line : T={t,u,v})
    (a : u ≠ t) (b : v ≠ t) (c : v ≠ u) (s : G) (m : s ∈ safe1063 S O T) :
    s-((u-t)+(v-t)) ∈ S ∧ s-((u-v)+(u-t)) ∈ S := by
  have ms := (mem_sdiff.mp m).1
  have mu : u ∈ T := by simp [line]
  have mv : v ∈ T := by simp [line]
  have h := (mem_filter.mp mt).1
  have skip (w) (mw : w ∈ T) (ne : w ≠ t) : s-w+t ∉ S :=
    fun p => ne (separate1022 S T full (s-w) w mw t h (by simpa using ms) p)
  have first : s-((u-t)+(v-t)) ∈ S := by
    obtain ⟨w,mw,p⟩ := in_diff.mp (force1063 S O T lock t mt s m u mu v mv)
    simp only [line,mem_insert,mem_singleton] at mw
    rcases mw with e|e|e
    · rwa [e,show s-u-(v-t)+t=s-((u-t)+(v-t)) by abel] at p
    · exact (skip v mv b (by rwa [e,show s-u-(v-t)+u=s-v+t by abel] at p)).elim
    exact (skip u mu a (by rwa [e,show s-u-(v-t)+v=s-u+t by abel] at p)).elim
  refine ⟨first,?_⟩
  obtain ⟨w,mw,p⟩ := in_diff.mp (force1063 S O T lock t mt s m u mu u mu)
  simp only [line,mem_insert,mem_singleton] at mw
  rcases mw with e|e|e
  · apply False.elim
    apply c
    apply separate1022 S T full (s-((u-t)+(v-t))-u) v mv u mu
    · rwa [e,show s-u-(u-t)+t=s-((u-t)+(v-t))-u+v by abel] at p
    · rwa [sub_add_cancel]
  · exact (skip u mu a (by rwa [e,show s-u-(u-t)+u=s-u+t by abel] at p)).elim
  rwa [e,show s-u-(u-t)+v=s-((u-v)+(u-t)) by abel] at p
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma twins1064 (S : Finset G) (size : S.card=4) (d : G)
    (a : d ≠ 0) (b : 2 • d ≠ 0) (c : 3 • d ≠ 0)
    (x y : G) (ne : x ≠ y) (m : x ∈ S) (p : x+d ∈ S) (q : x+d+d ∈ S)
    (l : y ∈ S) (u : y+d ∈ S) (v : y+d+d ∈ S) :
    ∃ r, S={r,r+d,r+d+d,r+d+d+d} := by
  let V := S \ ends998 S d 0
  have good (z) (w : z ∈ S) (h : z+d ∈ S) : z ∈ V :=
    mem_sdiff.mpr ⟨w,fun e => (mem_filter.mp e).2.1 h⟩
  have f : x ∈ V := good x m p
  have g : x+d ∈ V := good _ p q
  have j : y ∈ V := good y l u
  have k : y+d ∈ V := good _ u v
  have z : 3 ≤ V.card := by
    have xi : x+d ≠ x := by simpa using a
    by_cases h : y=x+d
    · have r : y+d ≠ x := by rw [h,add_assoc];simpa [two_smul] using b
      have t : y+d ≠ x+d := fun e => ne (add_right_cancel e).symm
      have w := card_le_card (insert_subset k (insert_subset g (singleton_subset_iff.mpr f)))
      simpa [r,t,xi] using w
    have w := card_le_card (insert_subset j (insert_subset g (singleton_subset_iff.mpr f)))
    simpa [h,ne.symm,xi] using w
  have l' : V.card + (ends998 S d 0).card = S.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  rcases shape1055 S d a b (by omega) (by omega) size.le with ⟨r,w⟩|⟨_,bad,_⟩
  · exact ⟨r,by simpa only [size,if_neg (by decide : ¬(4:ℕ)=3)] using w⟩
  exact (c bad).elim

lemma quad1064 (S : Finset G) (size : S.card=4) (d e : G)
    (a : d ≠ 0) (b : e ≠ 0) (c : d+e ≠ 0) (ne : d ≠ e)
    (s : G) (m : s ∈ S) (p : s+d ∈ S) (q : s+e ∈ S) (l : s+(d+e) ∈ S) :
    S={s,s+d,s+e,s+(d+e)} := by
  have f : s ≠ s+d := Ne.symm (by simpa using a)
  have g : s ≠ s+e := Ne.symm (by simpa using b)
  have w : s ≠ s+(d+e) := Ne.symm (by simpa using c)
  have k : s+d ≠ s+e := fun h => ne (add_left_cancel h)
  have r : s+d ≠ s+(d+e) := Ne.symm (by rw [← add_assoc];simpa using b)
  have t : s+e ≠ s+(d+e) := Ne.symm (by rw [add_comm d,← add_assoc];simpa using a)
  exact (eq_of_subset_of_card_le
    (insert_subset m (insert_subset p (insert_subset q (singleton_subset_iff.mpr l))))
    (by simp [size,f,g,w,k,r,t])).symm
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def ray1065 (t u v : Fin n) := -((u-v)+(u-t))

lemma nonzero1065 (T : Finset (Fin n)) (hard : hard1058 T)
    (t u v : Fin n) (line : T={t,u,v}) : ray1065 t u v ≠ 0 := by
  intro e
  have q := neg_eq_zero.mp e
  apply hard.2.2.2
  refine ⟨t,u-t,?_⟩
  rw [show t+(u-t)+(u-t)=v by rw [show t+(u-t)+(u-t)=v+((u-v)+(u-t)) by abel,q,add_zero],
    add_sub_cancel,line]

lemma sum1065 (t u v : Fin n) : ray1065 t u v+ray1065 t v u = -((u-t)+(v-t)) := by
  unfold ray1065
  abel

lemma order1065 (T : Finset (Fin n)) (hard : hard1058 T)
    (t u v : Fin n) (line : T={t,u,v}) (e : ray1065 t u v=ray1065 t v u) :
    3 • ray1065 t u v ≠ 0 := by
  intro h
  have q : 3 • (u-v)=0 := by
    rw [show 3 • (u-v)=ray1065 t v u-ray1065 t u v by unfold ray1065;abel,e,sub_self]
  have p : 3 • (u-t)=0 := by
    rw [show (3 • (u-t) : Fin n)= -(3 • ray1065 t u v : Fin n)-3 • (u-v) by unfold ray1065;abel,h,q]
    simp
  have same (x) (m : x ∈ T) : 3 • x = 3 • t := by
    rw [smul_sub,sub_eq_zero] at p q
    simp only [line,mem_insert,mem_singleton] at m
    rcases m with l|l|l
    · rw [l]
    · rw [l,p]
    rw [l,← q,p]
  apply hard.2.1
  intro x mx y my
  rw [show 6=2*3 by decide,mul_smul,smul_sub,same x mx,same y my,sub_self,smul_zero]

def pattern1065 (d e : Fin n) :=
  if d=e then ({0,d,d+d,d+d+d} : Finset (Fin n)) else {0,d,e,d+e}

lemma normal1065 (S U T : Finset (Fin n)) (hard : hard1058 T)
    (lock : tight S (U \ S) T) (exp : exception1027 S U T 4)
    (t u v : Fin n) (mt : t ∈ clean962 S (U \ S) T) (line : T={t,u,v})
    (a : u ≠ t) (b : v ≠ t) (c : v ≠ u) :
    ∃ r, shift S r = pattern1065 (ray1065 t u v) (ray1065 t v u) := by
  let d := ray1065 t u v
  let e := ray1065 t v u
  have da : d ≠ 0 := nonzero1065 T hard _ _ _ line
  have eb : e ≠ 0 := nonzero1065 T hard _ _ _ (by rw [line,pair_comm u v])
  have sum : d+e ≠ 0 := by
    intro w
    have q := neg_eq_zero.mp ((sum1065 t u v).symm.trans w)
    apply hard.2.2.2
    refine ⟨u,t-u,?_⟩
    rw [show u+(t-u)+(t-u)=v by rw [show u+(t-u)+(t-u)=v-((u-t)+(v-t)) by abel,q,sub_zero],
      add_sub_cancel,line,insert_comm u t]
  obtain ⟨size,busy,_⟩ := (shared1027 S U T hard.1 lock exp.2.1).2.1 exp
  have full : (diffSet S T).card=S.card*T.card := by rw [size,hard.1,exp.1]
  have h := core1063 S (U \ S) T full
  rw [exp.1,busy] at h
  obtain ⟨x,m,y,p,ne⟩ := one_lt_card.mp
    (show 1 < (safe1063 S (U \ S) T).card by omega)
  have f (s) (ms : s ∈ safe1063 S (U \ S) T) :
      s ∈ S ∧ s+d ∈ S ∧ s+e ∈ S ∧ s+(d+e) ∈ S := by
    obtain ⟨l,r⟩ := shape1063 S _ T lock full t u v mt line a b c s ms
    have w := (shape1063 S _ T lock full t v u mt (by rw [line,pair_comm u v]) b a c.symm s ms).2
    rw [show d+e= -((u-t)+(v-t)) from sum1065 _ _ _]
    rw [sub_eq_add_neg s] at r w l
    exact ⟨(mem_sdiff.mp ms).1,r,w,l⟩
  obtain ⟨mx,dx,ex,sx⟩ := f x m
  change ∃ r, shift S r = pattern1065 d e
  by_cases eq : d=e
  · obtain ⟨my,dy,_,sy⟩ := f y p
    rw [← eq,← add_assoc] at sx sy
    obtain ⟨r,z⟩ := twins1064 S exp.1 d da (by rw [two_smul];rwa [← eq] at sum)
      (order1065 T hard _ _ _ line eq) x y ne mx dx sx my dy sy
    refine ⟨r,?_⟩
    ext w
    rw [shift_mem,z,pattern1065,if_pos eq,show r+d+d+d=d+d+d+r by abel,
      show r+d+d=d+d+r by abel,show r+d=d+r by abel]
    simp
  refine ⟨x,?_⟩
  have z := quad1064 S exp.1 d e da eb sum eq x mx dx ex sx
  ext w
  rw [shift_mem,z,pattern1065,if_neg eq,show x+d=d+x by abel,
    show x+e=e+x by abel,show x+(d+e)=d+e+x by abel]
  simp
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma inside1066 {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {S O T : Finset G} {t : G} (m : t ∈ clean962 S O T) : t ∈ T := (mem_filter.mp m).1

theorem three1066 (T U : Finset (Fin n)) (R : I → Finset (Fin n)) (E : Finset I)
    (hard : hard1058 T) (sub : ∀ i ∈ E, R i ⊆ U) (dis : Set.PairwiseDisjoint (E : Set I) R)
    (lock : ∀ i ∈ E, tight (R i) (U \ R i) T)
    (bad : ∀ i ∈ E, exception1027 (R i) U T 4) : E.card ≤ 3 := by
  have pick (i : I) : ∃ t, i ∈ E → t ∈ clean962 (R i) (U \ R i) T := by
    by_cases m : i ∈ E
    · have h := bad i m
      obtain ⟨size,busy,_⟩ := (shared1027 (R i) U T hard.1 (lock i m) h.2.1).2.1 h
      have l := many1034 (R i) (U \ R i) T (by rw [size,h.1,hard.1])
      rw [hard.1,busy] at l
      obtain ⟨t,mt⟩ := card_pos.mp (by omega : 0 < (clean962 (R i) (U \ R i) T).card)
      exact ⟨t,fun _ => mt⟩
    exact ⟨0,fun c => (m c).elim⟩
  choose t clean using pick
  have mem (i) (m : i ∈ E) := inside1066 (clean i m)
  apply le_trans _ hard.1.le
  refine card_le_card_of_injOn t (fun i m => mem i m) ?_
  intro i m j p e
  by_contra ne
  obtain ⟨u,mu,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({t i} : Finset (Fin n)).card < T.card by rw [card_singleton,hard.1];decide)
  rw [mem_singleton] at nz
  obtain ⟨v,line,b,c⟩ := third1022 T hard.1 _ _ (mem i m) mu nz
  obtain ⟨x,l⟩ := normal1065 _ _ _ hard (lock _ m) (bad _ m) _ _ _ (clean _ m) line nz b c
  obtain ⟨y,r⟩ := normal1065 _ _ _ hard (lock _ p) (bad _ p) _ _ _
    (show t i ∈ clean962 (R j) (U \ R j) T by rw [e];exact clean _ p) line nz b c
  have cost (k) (q : k ∈ E) : over1032 (R k) U T := ⟨lock _ q,.inr (bad _ q)⟩
  apply avoid1032 _ _ _ _ hard.1 (cost i m) (cost j p) (sub _ p) (dis m p ne) (y-x)
  intro z mz
  have w : z-x ∈ shift (R i) x := mem_image_of_mem _ mz
  rw [l,← r,shift_mem,show z-x+y=z+(y-x) by abel] at w
  exact w
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma order1068 (T : Finset (Fin n)) (hard : hard1058 T)
    (t u v : Fin n) (line : T={t,u,v}) (e : ray1065 t u v=ray1065 t v u) :
    6 • ray1065 t u v ≠ 0 := by
  intro h
  have q : 6 • (u-v)=0 := by
    rw [show 6 • (u-v)=2 • (ray1065 t v u-ray1065 t u v) by unfold ray1065;abel,e,sub_self,smul_zero]
  have p : 6 • (u-t)=0 := by
    rw [show (6 • (u-t) : Fin n)= -(6 • ray1065 t u v : Fin n)-6 • (u-v) by unfold ray1065;abel,h,q]
    simp
  have same (x) (m : x ∈ T) : 6 • x = 6 • t := by
    rw [smul_sub,sub_eq_zero] at p q
    simp only [line,mem_insert,mem_singleton] at m
    rcases m with l|l|l
    · rw [l]
    · rw [l,p]
    rw [l,← q,p]
  apply hard.2.1
  intro x mx y my
  rw [smul_sub,same x mx,same y my,sub_self]

theorem loss1068 (S U T : Finset (Fin n)) (hard : hard1058 T)
    (lock : tight S (U \ S) T) (exp : exception1027 S U T 3)
    (ord : rigid975 S 6 ∨ ¬ap1056 S)
    (full : (diffSet S T).card=9) :
    (cross S (U \ S) T).card=3 := by
  have small := (shared1027 S U T hard.1 lock exp.2.1).2.2 exp
  by_contra no
  have low : (cross S (U \ S) T).card ≤ 2 := by omega
  have eq : (diffSet S T).card=S.card*T.card := by rw [full,exp.1,hard.1]
  have l := many1034 S (U \ S) T eq
  have r := core1063 S (U \ S) T eq
  rw [hard.1] at l
  rw [exp.1] at r
  obtain ⟨t,mt⟩ := card_pos.mp (by omega : 0 < (clean962 S (U \ S) T).card)
  obtain ⟨x,mx⟩ := card_pos.mp (by omega : 0 < (safe1063 S (U \ S) T).card)
  obtain ⟨u,mu,a⟩ := exists_mem_notMem_of_card_lt_card
    (show ({t} : Finset (Fin n)).card < T.card by rw [card_singleton,hard.1];decide)
  rw [mem_singleton] at a
  obtain ⟨v,line,b,c⟩ := third1022 T hard.1 _ _ (inside1066 mt) mu a
  let d := ray1065 t u v
  let e := ray1065 t v u
  have da : d ≠ 0 := nonzero1065 T hard _ _ _ line
  have eb : e ≠ 0 := nonzero1065 T hard _ _ _ (by rw [line,pair_comm u v])
  have sum : d+e ≠ 0 := by
    intro w
    have q := neg_eq_zero.mp ((sum1065 t u v).symm.trans w)
    apply hard.2.2.2
    refine ⟨u,t-u,?_⟩
    rw [show u+(t-u)+(t-u)=v by rw [show u+(t-u)+(t-u)=v-((u-t)+(v-t)) by abel,q,sub_zero],
      add_sub_cancel,line,insert_comm u t]
  have m := (mem_sdiff.mp mx).1
  obtain ⟨h,p⟩ := shape1063 S _ T lock eq t u v mt line a b c x mx
  have q := (shape1063 S _ T lock eq t v u mt (by rw [line,pair_comm u v]) b a c.symm x mx).2
  rw [sub_eq_add_neg x] at h p q
  rw [← sum1065] at h
  change x+d ∈ S at p
  change x+e ∈ S at q
  change x+(d+e) ∈ S at h
  have i : x ≠ x+d := Ne.symm (by simpa using da)
  have j : x ≠ x+(d+e) := Ne.symm (by simpa using sum)
  have k : x+d ≠ x+(d+e) := Ne.symm (by rw [← add_assoc];simpa using eb)
  have shape : S={x,x+d,x+(d+e)} :=
    (eq_of_subset_of_card_le (insert_subset m (insert_subset p (singleton_subset_iff.mpr h)))
      (by simp [exp.1,i,j,k])).symm
  have same : d=e := by
    rw [shape,mem_insert,mem_insert,mem_singleton] at q
    rcases q with w|w|w
    · exact (eb (by simpa using w)).elim
    · exact (add_left_cancel w).symm
    · exact (da (add_right_cancel ((add_left_cancel w).symm.trans (zero_add e).symm))).elim
  have six := ord.resolve_right (fun nap => nap ⟨x,d,by rwa [← same,← add_assoc] at shape⟩)
  have z := six _ p _ m
  rw [add_sub_cancel_left] at z
  exact order1068 T hard _ _ _ line same z
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def fee1069 (S T : Finset (Fin n)) := if (diffSet S T).card=8 then 1 else 3

open scoped Classical in
theorem cost1069 (S U T : Finset (Fin n)) (hard : hard1058 T) (lo : 3 ≤ S.card)
    (lock : tight S (U \ S) T) (ord : S.card=3 → rigid975 S 6 ∨ ¬ap1056 S) :
    charge991 S (U \ S) T ≤ tri944 S.card + 12*(if high1026 S U T then 1 else 0)
      + (if exception1027 S U T 3 then fee1069 S T else 0)
      + 3*(if exception1027 S U T 4 then 1 else 0) := by
  by_cases c : exception1027 S U T 3
  swap
  · simpa only [if_neg c,mul_zero] using cost1028 S U T hard.1 lo lock
  have h := cost1027 S _ T hard.1 (dis1006 (U:=U))
  have p := (shared1027 S U T hard.1 lock c.2.1).2.2 c
  rw [hard.1,c.1] at h
  rw [if_pos c,c.1,show tri944 3=42 by rfl]
  unfold fee1069
  rcases p.2 with ⟨x,_⟩|⟨x,b,_⟩
  · have := loss1068 S U T hard lock c (ord c.1) x
    rw [if_neg (show (diffSet S T).card≠8 by omega)]
    omega
  rw [if_pos x]
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def bound1070 (n : ℕ) [NeZero n] : Prop :=
  ∀ (T U : Finset (Fin n)) (R : Fin n → Finset (Fin n)) (D : Finset (Fin n)),
    hard1058 T → 7*U.card+21 ≤ 3*n → (∀ x, x ∈ diffSet U T) →
    (∀ i ∈ D, R i ⊆ U) → Set.PairwiseDisjoint (↑(D) : Set (Fin n)) R →
    (∀ i ∈ D, tight (R i) (U \ R i) T) →
    (∀ i ∈ D, exception1027 (R i) U T 3 ∧ (rigid975 (R i) 6 ∨ ¬ap1056 (R i))) →
    (∑ i ∈ D, fee1069 (R i) T) ≤ 21

theorem reduce1070 (bound : bound1070 n) : middle1057 n := by
  classical
  intro V budget L
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    intro good
    by_cases h : ∃ t ∈ L, hard1058 (V t)
    swap
    · refine prefix1046 V budget L fun i mi => ⟨(good i mi).1,fun e => ?_⟩
      by_cases f : rigid975 (V i) 6
      · exact .inl f
      right
      by_contra no
      exact h ⟨i,mi,e,f,no,((good i mi).2 e).resolve_left f⟩
    obtain ⟨t,mt,hard⟩ := h
    have ht := hard.1
    let A := L.erase t
    obtain ⟨w,ok⟩ := ih A (erase_ssubset mt) (fun _ q => good _ (mem_of_mem_erase q))
    by_contra no
    have z : ¬∃ g, placed V (insert t A) g := by rwa [show A=L.erase t from rfl,insert_erase mt]
    obtain ⟨fail,locked⟩ := stuck981 V A w ok t z
    let R := fun i => shift (V i) (w i)
    let U := used981 V A w
    have eq (i) : (R i).card = (V i).card := shift_size _ _
    have size (i) (m : i ∈ A) : 3 ≤ (R i).card := by
      rw [eq]; exact (good i (mem_of_mem_erase m)).1
    have sub (i) (m : i ∈ A) : R i ⊆ U := fun _ p => mem_biUnion.mpr ⟨i,m,p⟩
    have room : (∑ i ∈ A, tri944 (R i).card) + 42 < 6*n := by
      have l := (sum_le_sum_of_subset (subset_univ (insert t A)) :
        ∑ i ∈ insert t A, tri944 (V i).card ≤ ∑ i, tri944 (V i).card)
      rw [sum_insert (show t ∉ A from notMem_erase _ _),ht,show tri944 3=42 by rfl,add_comm] at l
      simp only [eq]
      exact l.trans_lt budget.2.2.2.2.2.2.1
    have cap : 7*U.card+21 ≤ 3*n := by
      have le : U.card ≤ ∑ i ∈ A, (R i).card := card_biUnion_le
      have c := sum_le_sum (s:=A) (f:=fun i => 14*(R i).card) (g:=fun i => tri944 (R i).card)
        (by intro i m;have := size i m;unfold tri944;split_ifs <;> omega)
      rw [← mul_sum] at c
      omega
    have ord (i) (m : i ∈ A) (c : (R i).card=3) : rigid975 (R i) 6 ∨ ¬ap1056 (R i) :=
      ((good i (mem_of_mem_erase m)).2 ((eq i).symm.trans c)).imp
        (shiftRigid1041 _ _ _) (keep1058 _ _)
    let C := A.filter fun i => high1026 (R i) U (V t)
    let D := A.filter fun i => exception1027 (R i) U (V t) 3
    let E := A.filter fun i => exception1027 (R i) U (V t) 4
    have one : C.card ≤ 1 := by
      refine card_le_one.mpr fun i m j p => ?_
      obtain ⟨a,u⟩ := mem_filter.mp m
      obtain ⟨b,v⟩ := mem_filter.mp p
      by_contra ne
      exact single1026 (R i) (R j) (V t) U ht (.inl hard.2.1) u v (sub _ b) (ok _ a _ b ne)
    have point (i) (hi : i ∈ A) :
        charge991 (R i) (U \ R i) (V t) ≤ tri944 (R i).card + 12*(if i ∈ C then 1 else 0)
        + (if i ∈ D then fee1069 (R i) (V t) else 0) + 3*(if i ∈ E then 1 else 0) := by
      simpa only [C,D,E,mem_filter,hi,true_and] using cost1069 (R i) U (V t) hard (size i hi) (locked i hi) (ord i hi)
    have count (V : Finset (Fin n)) (p : V ⊆ A) :
        (∑ i ∈ A, if i ∈ V then 1 else 0 : ℕ) = V.card := by
      rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr p]
    have sum := (covered991 A R U ∅ (V t) sub (by simp [U,used981,R]) fail).trans
      (Nat.add_le_add_left (sum_le_sum point) _)
    have ca : C ⊆ A := filter_subset _ _
    have da : D ⊆ A := filter_subset _ _
    have ea : E ⊆ A := filter_subset _ _
    rw [Fintype.card_fin,card_empty,zero_mul,mul_zero,zero_add,sum_add_distrib,
      sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,count C ca,count E ea,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr da] at sum
    have e := three1066 (V t) U R E hard (fun i m => sub i (ea m))
      (fun i m j p => ok i (ea m) j (ea p)) (fun i m => locked i (ea m)) (fun _ m => (mem_filter.mp m).2)
    have d := bound (V t) U R D hard cap fail (fun i m => sub i (da m))
      (fun i m j p => ok i (da m) j (da p)) (fun i m => locked i (da m))
      (fun i m => ⟨(mem_filter.mp m).2,ord i (da m) (mem_filter.mp m).2.1⟩)
    omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def clash1075 (S U T : Finset (Fin n)) (x y a b : Fin n) :=
  y ≠ x ∧ a ∈ hit T S y ∧ b ∈ hit T U y ∧ a ≠ b

lemma low1075 (S U T : Finset (Fin n)) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T)
    (x y : Fin n) (big : 4 ≤ load1048 S U T x) (ne : y ≠ x) :
    load1048 S U T y ≤ 1 := by
  have b := (sum_le_sum_of_subset (f:=load1048 S U T)
    (subset_univ ({y,x} : Finset (Fin n)))).trans (slack1048 S U T ht sub cost)
  rw [sum_insert (by simp [ne]),sum_singleton] at b
  omega

lemma slim1075 (S U T : Finset (Fin n)) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T)
    (x y : Fin n) (big : 4 ≤ load1048 S U T x) (ne : y ≠ x) :
    (hit T S y).card ≤ 1 := by
  have b := low1075 S U T ht sub cost x y big ne
  have e : hit T S y ⊆ hit T U y :=
    fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,sub (mem_filter.mp m).2⟩
  have := card_le_card e
  by_contra! h
  have z := Nat.mul_le_mul (show 2 ≤ (hit T S y).card by omega)
    (show 1 ≤ (hit T U y).card-1 by omega)
  unfold load1048 at b
  omega

lemma single1075 (S U T : Finset (Fin n)) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T)
    (x : Fin n) (big : 4 ≤ load1048 S U T x)
    {y a b z c d} (l : clash1075 S U T x y a b) (r : clash1075 S U T x z c d) :
    a=c ∧ b=d := by
  have pos {y a b} (h : clash1075 S U T x y a b) :
      0 < (hit T S y).card ∧ 1 < (hit T U y).card := by
    obtain ⟨_,m,w,e⟩ := h
    exact ⟨card_pos.mpr ⟨a,m⟩,one_lt_card.mpr
      ⟨a,mem_filter.mpr ⟨(mem_filter.mp m).1,sub (mem_filter.mp m).2⟩,b,w,e⟩⟩
  have k {y a b} (h : clash1075 S U T x y a b) : 0 < load1048 S U T y :=
    Nat.mul_pos (pos h).1 (Nat.sub_pos_of_lt (pos h).2)
  have same : z=y := by
    by_contra ne
    have := three1049 S U T ht sub cost x y z l.1 r.1 ne
    have := k l
    have := k r
    omega
  subst z
  have ac := card_le_one.mp (slim1075 S U T ht sub cost x y big l.1) a l.2.1 c r.2.1
  subst c
  refine ⟨rfl,?_⟩
  by_contra ne
  have m := l.2.1
  have inc : ({a,b,d} : Finset (Fin n)) ⊆ hit T U y :=
    insert_subset (mem_filter.mpr ⟨(mem_filter.mp m).1,sub (mem_filter.mp m).2⟩)
      (insert_subset l.2.2.1 (singleton_subset_iff.mpr r.2.2.1))
  have bnd := card_le_card inc
  simp [l.2.2.2,r.2.2.2,ne] at bnd
  have b := low1075 S U T ht sub cost x y big l.1
  have z := Nat.mul_le_mul (pos l).1 (show 2 ≤ (hit T U y).card-1 by omega)
  unfold load1048 at b
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def move1076 (S U T : Finset (Fin n)) (x t u v : Fin n) :=
  x+u-v ∈ privateShifts S (U \ S) T ∧ u-t ∈ shifts S (U \ S) T

lemma broken1076 (S U T : Finset (Fin n))
    (x t u v : Fin n) (mt : t ∈ T) (mu : u ∈ T) (mv : v ∈ T)
    (a : u ≠ t) (c : v ≠ u) (miss : x+t ∉ S) (m : x+u ∈ S)
    (no : ¬move1076 S U T x t u v) :
    ∃ y p q, clash1075 S U T x y p q ∧ (p=v ∨ (p=t ∧ q=u)) := by
  by_cases f : u-t ∈ shifts S (U \ S) T
  · have d : x+u-v ∈ diffSet S T := in_diff.mpr ⟨v,mv,by simpa using m⟩
    have e : x+u-v ∈ diffSet (U \ S) T := by
      by_contra h
      exact no ⟨mem_sdiff.mpr ⟨d,h⟩,f⟩
    obtain ⟨b,mb,w⟩ := in_diff.mp e
    refine ⟨x+u-v,v,b,⟨?_,mem_filter.mpr ⟨mv,?_⟩,mem_filter.mpr ⟨mb,?_⟩,?_⟩,.inl rfl⟩
    · intro h
      exact c (add_left_cancel (sub_eq_iff_eq_add.mp h)).symm
    · rwa [add_comm,sub_add_cancel]
    · rw [add_comm]; exact (mem_sdiff.mp w).1
    intro h
    exact (mem_sdiff.mp w).2 (by rwa [← h,sub_add_cancel])
  have d : u-t ∈ diffSet T T := in_diff.mpr ⟨t,mt,by simpa using mu⟩
  have g : ¬∀ s ∈ S, s+(u-t) ∉ U \ S := fun h => f (allow1032 d h)
  push Not at g
  obtain ⟨s,ms,h⟩ := g
  refine ⟨s-t,t,u,⟨?_,mem_filter.mpr ⟨mt,by simpa using ms⟩,
    mem_filter.mpr ⟨mu,?_⟩,a.symm⟩,.inr ⟨rfl,rfl⟩⟩
  · intro l
    exact miss (by rwa [← sub_eq_iff_eq_add.mp l])
  rw [show u+(s-t)=s+(u-t) by abel]
  exact (mem_sdiff.mp h).1

lemma moveEither1076 (S U T : Finset (Fin n)) (ht : T.card=3) (sub : S ⊆ U) (cost : over1032 S U T)
    (x t u v : Fin n) (mt : t ∈ T) (mu : u ∈ T) (mv : v ∈ T)
    (a : u ≠ t) (b : v ≠ t) (c : v ≠ u) (miss : x+t ∉ S) (m : x+u ∈ S) (p : x+v ∈ S)
    (big : 4 ≤ load1048 S U T x) :
    move1076 S U T x t u v ∨ move1076 S U T x t v u := by
  by_contra! h
  obtain ⟨y,i,j,l,e⟩ := broken1076 S U T x t u v mt mu mv a c miss m h.1
  obtain ⟨z,k,w,r,g⟩ := broken1076 S U T x t v u mt mv mu b c.symm miss p h.2
  obtain ⟨d,f⟩ := single1075 S U T ht sub cost x big l r
  grind
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma eight1077 (S U T : Finset (Fin n)) (hard : hard1058 T) (sub : S ⊆ U)
    (lock : tight S (U \ S) T) (exc : exception1027 S U T 3)
    (x t u v : Fin n) (line : T={t,u,v}) (b : v ≠ t) (c : v ≠ u)
    (miss : x+t ∉ S) (m : x+u ∈ S) (p : x+v ∈ S)
    (big : 4 ≤ load1048 S U T x) (can : move1076 S U T x t u v) :
    shift S x = {u,v,t-v+t} := by
  have mt : t ∈ T := by simp [line]
  have mv : v ∈ T := by simp [line]
  have q : x+t-v ∈ diffSet S T := private_minus_shifts lock
    (in_diff.mpr ⟨_,can.2,by rw [show x+t-v+(u-t)=x+u-v by abel]; exact can.1⟩)
  have third : x+(t-v+t) ∈ S := by
    obtain ⟨w,mw,h⟩ := in_diff.mp q
    simp only [line,mem_insert,mem_singleton] at mw
    rcases mw with e|e|e
    · rwa [e,show x+t-v+t=x+(t-v+t) by abel] at h
    · have low := slim1075 S U T hard.1 sub ⟨lock,.inl exc⟩ x (x+u-v) big
        (fun h => c (add_left_cancel (sub_eq_iff_eq_add.mp h)).symm)
      exact (b (card_le_one.mp low v (mem_filter.mpr ⟨mv,by rwa [add_comm,sub_add_cancel]⟩)
        t (mem_filter.mpr ⟨mt,by rwa [e,show x+t-v+u=t+(x+u-v) by abel] at h⟩))).elim
    exact (miss (by rwa [e,sub_add_cancel] at h)).elim
  have i : u ≠ t-v+t := by
    intro e
    apply nonzero1065 T hard v t u (by rw [line,insert_comm v t,pair_comm v u])
    unfold ray1065
    rw [e];abel
  have j : v ≠ t-v+t := by
    intro e
    apply hard.2.2.1
    exact ⟨v,mv,t,mt,b,by rw [show 2 • (v-t)=v-(t-v+t) by abel,sub_eq_zero]; exact e⟩
  symm
  refine eq_of_subset_of_card_le (insert_subset ?_ (insert_subset ?_ (singleton_subset_iff.mpr ?_))) ?_
  · rwa [shift_mem,add_comm]
  · rwa [shift_mem,add_comm]
  · rwa [shift_mem,add_comm]
  simp [shift_size,exc.1,i,j,c.symm]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

def list1078 (T : Finset (Fin n)) :=
  T.offDiag.image fun p => insert (p.1-p.2+p.1) (T.erase p.1)

theorem code1078 (S U T : Finset (Fin n)) (hard : hard1058 T) (sub : S ⊆ U)
    (lock : tight S (U \ S) T) (exc : exception1027 S U T 3)
    (size : (diffSet S T).card=8) : ∃ x, shift S x ∈ list1078 T := by
  obtain ⟨x,mx,h⟩ := overlap1048 S U T hard.1 lock exc size
  have big := (crowd1048 S U T hard.1 sub x mx h).2
  obtain ⟨u,mu,v,mv,c⟩ := one_lt_card.mp h
  obtain ⟨hu,p⟩ := mem_filter.mp mu
  obtain ⟨hv,q⟩ := mem_filter.mp mv
  rw [add_comm] at p q
  obtain ⟨t,l,a,b⟩ := third1022 T hard.1 u v hu hv c.symm
  have line : T={t,u,v} := by rw [l,insert_comm t u,pair_comm t v]
  have mt : t ∈ T := by simp [line]
  have miss : x+t ∉ S := by
    obtain ⟨_,w,mw,e⟩ := cross1003.mp mx
    have r := (mem_sdiff.mp e).2
    simp only [line,mem_insert,mem_singleton] at mw
    rcases mw with g|g|g
    · rwa [g] at r
    · exact (r (by rwa [g])).elim
    exact (r (by rwa [g])).elim
  have er : T.erase t={u,v} := by rw [line,erase_insert (by simp [a,b])]
  refine ⟨x,?_⟩
  rcases moveEither1076 S U T hard.1 sub ⟨lock,.inl exc⟩ x t u v mt hu hv a.symm b.symm c.symm
    miss p q big with can|can
  · have eq := eight1077 S U T hard sub lock exc x t u v line b.symm c.symm miss p q big can
    refine mem_image.mpr ⟨(t,v),mem_offDiag.mpr ⟨mt,hv,b⟩,?_⟩
    change insert (t-v+t) (T.erase t) = _
    rw [eq,er,insert_comm (t-v+t) u,pair_comm (t-v+t) v]
  have eq := eight1077 S U T hard sub lock exc x t v u (by rw [line,pair_comm u v])
    a.symm c miss q p big can
  refine mem_image.mpr ⟨(t,u),mem_offDiag.mpr ⟨mt,hu,a⟩,?_⟩
  change insert (t-u+t) (T.erase t) = _
  rw [eq,er,pair_comm u v,insert_comm (t-u+t) v,pair_comm (t-u+t) u]

theorem cap1078 (D : Finset I) (R : I → Finset (Fin n)) (U T : Finset (Fin n))
    (ht : T.card=3) (sub : ∀ i ∈ D, R i ⊆ U) (dis : Set.PairwiseDisjoint (D : Set I) R)
    (cost : ∀ i ∈ D, over1032 (R i) U T) (V : Finset (Finset (Fin n)))
    (codes : ∀ i ∈ D, ∃ x, shift (R i) x ∈ V) : D.card ≤ V.card := by
  have pick (i : I) : ∃ x, i ∈ D → shift (R i) x ∈ V := by
    by_cases h : i ∈ D
    · obtain ⟨x,m⟩ := codes i h
      exact ⟨x,fun _ => m⟩
    exact ⟨0,fun c => (h c).elim⟩
  choose x hit using pick
  refine card_le_card_of_injOn (fun i => shift (R i) (x i)) hit ?_
  intro i m j p e
  by_contra diff
  apply avoid1032 _ _ _ _ ht (cost _ m) (cost _ p) (sub _ p) (dis m p diff) (x j-x i)
  intro z mz
  have w : z-x i ∈ shift (R i) (x i) := mem_image_of_mem _ mz
  change shift (R i) (x i) = shift (R j) (x j) at e
  rw [e,shift_mem,show z-x i+x j=z+(x j-x i) by abel] at w
  exact w
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma faces1079 (S O T : Finset (Fin n)) (full : (diffSet S T).card=S.card*T.card)
    (ht : T.card=3) (y u v : Fin n) (line : T={y,u,v}) :
    face1050 S O T y + face1050 S O T (u) + face1050 S O T (v) ≤
      (cross S O T).card := by
  let V := fun t => (S.filter fun s => s-t ∈ cross S O T).image (fun s => s-t)
  have size (t) : (V t).card = face1050 S O T t :=
    card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have sep : Set.PairwiseDisjoint (T : Set (Fin n)) V := by
    intro u mu v mv ne
    apply disjoint_left.mpr
    intro x h g
    obtain ⟨s,m,rfl⟩ := mem_image.mp h
    obtain ⟨r,p,e⟩ := mem_image.mp g
    exact ne (separate1022 S T full (s-u) u mu v mv
      (by rw [sub_add_cancel]; exact (mem_filter.mp m).1)
      (by rw [← e,sub_add_cancel];exact (mem_filter.mp p).1))
  have sub : T.biUnion V ⊆ cross S O T := by
    intro x h
    obtain ⟨t,_,p⟩ := mem_biUnion.mp h
    obtain ⟨s,m,rfl⟩ := mem_image.mp p
    exact (mem_filter.mp m).2
  have b := card_le_card sub
  have ne : y ∉ ({u,v} : Finset (Fin n)) := by
    intro h
    rw [line,insert_eq_of_mem h] at ht
    have := card_insert_le (u) ({v} : Finset (Fin n))
    rw [card_singleton] at this
    omega
  have q : u ∉ ({v} : Finset (Fin n)) := by
    intro h
    rw [line,insert_eq_of_mem h] at ht
    have := card_insert_le y ({v} : Finset (Fin n))
    rw [card_singleton] at this
    omega
  rw [card_biUnion sep,line,sum_insert ne,sum_insert q,sum_singleton,← add_assoc] at b
  simpa only [size,line] using b

lemma select1079 (S U T : Finset (Fin n)) (ht : T.card=3) (sub : S ⊆ U)
    (cost : over1032 S U T) (full : (diffSet S T).card=S.card*T.card)
    (few : (cross S (U \ S) T).card ≤ 3) :
    ∃ t u v, T={t,u,v} ∧ u ≠ t ∧ v ≠ t ∧ v ≠ u ∧
      u-t ∈ shifts S (U \ S) T ∧ face1050 S (U \ S) T v ≤ 1 ∧
      (face1050 S (U \ S) T u ≤ 1 ∨ v-t ∈ shifts S (U \ S) T) := by
  let O := U \ S
  by_cases h : ∃ t ∈ T, face1050 S O T t=0
  · obtain ⟨t,mt,zero⟩ := h
    obtain ⟨u,mu,a⟩ := exists_mem_notMem_of_card_lt_card
      (show ({t} : Finset (Fin n)).card < T.card by rw [card_singleton,ht];decide)
    rw [mem_singleton] at a
    obtain ⟨v,line,b,c⟩ := third1022 T ht t u mt mu a
    have mv : v ∈ T := by simp [line]
    have p := clean1050 S O T t mt zero u mu
    have q := clean1050 S O T t mt zero v mv
    have w := (faces1079 S O T full ht t u v line).trans few
    by_cases small : face1050 S O T v ≤ 1
    · exact ⟨t,u,v,line,a,b,c,p,small,.inr q⟩
    exact ⟨t,v,u,by rw [line,pair_comm u v],b,a,c.symm,q,
      (show face1050 S O T u ≤ 1 by omega),.inr p⟩
  push Not at h
  obtain ⟨t,mt,u,mu,a,f⟩ := free1031 T U S ht sub (info1032 S U T ht cost).2.2.1
  obtain ⟨v,line,b,c⟩ := third1022 T ht t u mt mu a
  have mv : v ∈ T := by simp [line]
  have w := (faces1079 S O T full ht t u v line).trans few
  have := h t mt
  have := h u mu
  have := h v mv
  refine ⟨t,u,v,line,a,b,c,?_,(show face1050 S O T v ≤ 1 by omega),
    .inl (show face1050 S O T u ≤ 1 by omega)⟩
  exact allow1032 (in_diff.mpr ⟨t,mt,by simpa using mu⟩) (fun s m p => f s m (mem_sdiff.mp p).1)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def step1080 (T : Finset (Fin n)) (t : Fin n) := 3 • t - ∑ w ∈ T, w

lemma stepEq1080 (T : Finset (Fin n)) (t u v : Fin n) (line : T={t,u,v})
    (a : u ≠ t) (b : v ≠ t) (c : v ≠ u) :
    step1080 T t = -((u-t)+(v-t)) := by
  unfold step1080
  rw [line,sum_insert (by simp [a.symm,b.symm]),sum_insert (by simp [c.symm]),sum_singleton]
  abel

lemma force1080 (S O T : Finset (Fin n)) (lock : tight S O T)
    (w s d : Fin n) (mw : w ∈ T) (ms : s ∈ S) (f : d ∈ shifts S O T)
    (no : s-w ∉ cross S O T) : s-w-d ∈ diffSet S T := by
  have x : s-w ∈ diffSet S T := in_diff.mpr ⟨w,mw,by simpa using ms⟩
  have p : s-w ∈ privateShifts S O T :=
    mem_sdiff.mpr ⟨x,fun h => no (cross1003.mpr ⟨x,in_diff.mp h⟩)⟩
  exact private_minus_shifts lock (in_diff.mpr ⟨_,f,by simpa using p⟩)

lemma edges1080 (S O T : Finset (Fin n)) (lock : tight S O T)
    (full : (diffSet S T).card=S.card*T.card)
    (t u v : Fin n) (line : T={t,u,v}) (a : u ≠ t) (b : v ≠ t) (c : v ≠ u)
    (f : u-t ∈ shifts S O T) (small : face1050 S O T v ≤ 1) :
    (ends998 S (step1080 T t) 0).card ≤ 1 := by
  refine le_trans (card_le_card ?_) small
  intro s m
  obtain ⟨ms,miss,_⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨ms,?_⟩
  by_contra no
  have mu : u ∈ T := by simp [line]
  have mv : v ∈ T := by simp [line]
  have h : t ∈ T := by simp [line]
  have skip (w) (mw : w ∈ T) (ne : w ≠ t) : s-w+t ∉ S :=
    fun p => ne (separate1022 S T full (s-w) w mw t h (by simpa using ms) p)
  obtain ⟨w,mw,p⟩ := in_diff.mp (force1080 S O T lock v s _ mv ms f no)
  simp only [line,mem_insert,mem_singleton] at mw
  rcases mw with e|e|e
  · apply miss
    rw [e] at p
    rwa [stepEq1080 T t u v line a b c,← sub_eq_add_neg,← show s-v-(u-t)+t=s-((u-t)+(v-t)) by abel]
  · exact skip v mv b (by rwa [e,show s-v-(u-t)+u=s-v+t by abel] at p)
  exact skip u mu a (by rwa [e,show s-v-(u-t)+v=s-u+t by abel] at p)

lemma ray1080 (S O T : Finset (Fin n)) (lock : tight S O T)
    (full : (diffSet S T).card=S.card*T.card)
    (t u v : Fin n) (line : T={t,u,v}) (a : u ≠ t) (b : v ≠ t) (c : v ≠ u)
    (f : u-t ∈ shifts S O T) (s : Fin n) (ms : s ∈ S) (first : s+step1080 T t ∈ S)
    (no : s-u ∉ cross S O T) :
    s+ray1065 t u v ∈ S := by
  have mu : u ∈ T := by simp [line]
  have mv : v ∈ T := by simp [line]
  have h : t ∈ T := by simp [line]
  have skip (w) (mw : w ∈ T) (ne : w ≠ t) : s-w+t ∉ S :=
    fun p => ne (separate1022 S T full (s-w) w mw t h (by simpa using ms) p)
  rw [stepEq1080 T t u v line a b c,← sub_eq_add_neg] at first
  rw [ray1065,← sub_eq_add_neg]
  obtain ⟨w,mw,p⟩ := in_diff.mp (force1080 S O T lock u s _ mu ms f no)
  simp only [line,mem_insert,mem_singleton] at mw
  rcases mw with e|e|e
  · apply False.elim
    apply c
    apply separate1022 S T full (s-((u-t)+(v-t))-u) v mv u mu
    · rwa [e,show s-u-(u-t)+t=s-((u-t)+(v-t))-u+v by abel] at p
    · rwa [sub_add_cancel]
  · exact (skip u mu a (by rwa [e,show s-u-(u-t)+u=s-u+t by abel] at p)).elim
  rwa [e,show s-u-(u-t)+v=s-((u-v)+(u-t)) by abel] at p
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def paths1081 (T : Finset (Fin n)) (t : Fin n) : Finset (Finset (Fin n)) :=
  let d := step1080 T t
  if 2 • d=0 then (T.erase t).image fun u => ({0,d,-d-3 • (u-t)} : Finset (Fin n))
  else {{0,d,d+d}}

lemma card1081 (T : Finset (Fin n)) (hard : hard1058 T) :
    (T.biUnion (paths1081 T)).card ≤ 5 := by
  have some : ∃ t ∈ T, 2 • step1080 T t ≠ 0 := by
    by_contra! h
    apply hard.2.1
    intro x mx y my
    rw [show 6 • (x-y)=2 • step1080 T x-2 • step1080 T y by unfold step1080;abel,
      h x mx,h y my,sub_self]
  obtain ⟨t,mt,ne⟩ := some
  have one : (paths1081 T t).card=1 := by simp [paths1081,ne]
  have two (x) (m : x ∈ T.erase t) : (paths1081 T x).card ≤ 2 := by
    simp only [paths1081]
    split
    · exact card_image_le.trans (by rw [card_erase_of_mem (mem_of_mem_erase m),hard.1])
    simp
  have b := sum_le_sum two
  rw [sum_const,card_erase_of_mem mt,hard.1,smul_eq_mul] at b
  apply card_biUnion_le.trans
  rw [← add_sum_erase T (fun x => (paths1081 T x).card) mt,one]
  omega

lemma normalize1081 (S : Finset (Fin n)) (size : S.card=3) (x d e : Fin n)
    (m : x ∈ S) (p : x+d ∈ S) (q : x+e ∈ S) (a : d ≠ 0) (b : e ≠ 0) (c : e ≠ d) :
    shift S x={0,d,e} := by
  symm
  refine eq_of_subset_of_card_le (insert_subset ?_ (insert_subset ?_ (singleton_subset_iff.mpr ?_))) ?_
  · simpa using m
  · rwa [shift_mem,add_comm]
  · rwa [shift_mem,add_comm]
  simp [shift_size,size,a.symm,b.symm,c.symm]

lemma flip1081 (S O T : Finset (Fin n)) (hard : hard1058 T) (size : S.card=3)
    (lock : tight S O T) (full : (diffSet S T).card=S.card*T.card)
    (t u v : Fin n) (line : T={t,u,v}) (a : u ≠ t) (b : v ≠ t) (c : v ≠ u)
    (f : u-t ∈ shifts S O T) (small : face1050 S O T u ≤ 1)
    (d : Fin n) (eq : d=step1080 T t) (nz : d ≠ 0) (two : 2 • d=0)
    (le : (ends998 S d 0).card ≤ 1) :
    ∃ x, shift S x ∈ paths1081 T t := by
  let L := S.filter fun s => s-u ∈ cross S O T
  have l : L.card ≤ 1 := small
  obtain ⟨x,m,h⟩ := exists_mem_notMem_of_card_lt_card
    (show (L ∪ ends998 S d 0).card < S.card from (card_union_le _ _).trans_lt (by omega))
  simp only [mem_union,not_or] at h
  have p : x+d ∈ S := by
    by_contra z
    exact h.2 (mem_filter.mpr ⟨m,z,by simpa using z⟩)
  have w := ray1080 S O T lock full t u v line a b c f x m (by rwa [← eq])
    (fun z => h.1 (mem_filter.mpr ⟨m,z⟩))
  have g : ray1065 t u v ≠ d := by
    rw [eq,stepEq1080 T t u v line a b c,← sum1065]
    exact fun e => nonzero1065 T hard t v u (by rw [line,pair_comm u v]) (by simpa using e.symm)
  have z := normalize1081 S size x d _ m p w nz (nonzero1065 T hard t u v line) g
  refine ⟨x,?_⟩
  simp only [paths1081,← eq,if_pos two]
  refine mem_image.mpr ⟨u,mem_erase.mpr ⟨a,by simp [line]⟩,?_⟩
  rw [z,show -d-3 • (u-t)=ray1065 t u v by
    rw [eq,stepEq1080 T t u v line a b c,ray1065];abel]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem nine1082 (S U T : Finset (Fin n)) (hard : hard1058 T) (sub : S ⊆ U)
    (lock : tight S (U \ S) T) (exc : exception1027 S U T 3)
    (size : (diffSet S T).card=9) : ∃ x, shift S x ∈ T.biUnion (paths1081 T) := by
  have full : (diffSet S T).card=S.card*T.card := by rw [size,exc.1,hard.1]
  have z := (shared1027 S U T hard.1 lock exc.2.1).2.2 exc
  obtain ⟨t,u,v,line,a,b,c,f,small,other⟩ := select1079 S U T hard.1 sub
    ⟨lock,.inl exc⟩ full (by omega)
  have mt : t ∈ T := by simp [line]
  let d := step1080 T t
  have nz : d ≠ 0 := by
    intro w
    have q := neg_eq_zero.mp ((stepEq1080 T t u v line a b c).symm.trans w)
    apply hard.2.2.2
    refine ⟨u,t-u,?_⟩
    rw [show u+(t-u)+(t-u)=v by rw [show u+(t-u)+(t-u)=v-((u-t)+(v-t)) by abel,q,sub_zero],
      add_sub_cancel,line,insert_comm u t]
  have le := edges1080 S _ T lock full t u v line a b c f small
  suffices ∃ x, shift S x ∈ paths1081 T t by
    obtain ⟨x,m⟩ := this
    exact ⟨x,mem_biUnion.mpr ⟨t,mt,m⟩⟩
  by_cases two : 2 • d=0
  · rcases other with other|other
    · exact flip1081 S _ T hard exc.1 lock full t u v line a b c f other d rfl nz two le
    exact flip1081 S _ T hard exc.1 lock full t v u (by rw [line,pair_comm u v])
      b a c.symm other small d rfl nz two le
  have hs := exc.1
  rcases shape1055 S d nz two le hs.ge (by omega) with ⟨x,m⟩|⟨bad,_⟩
  · rw [if_pos hs] at m
    have h := normalize1081 S hs x d (d+d) (by simp [m]) (by simp [m])
      (by rw [← add_assoc];simp [m]) nz (by simpa only [two_smul] using two) (by simpa using nz)
    refine ⟨x,?_⟩
    simp only [paths1081,if_neg (show 2 • step1080 T t ≠ 0 from two),mem_singleton]
    exact h
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem bound1083 : bound1070 n := by
  intro T U R D hard _ _ sub dis lock bad
  let p := fun i => (diffSet (R i) T).card=8
  let A := D.filter p
  let B := D.filter fun i => ¬p i
  have a : A ⊆ D := filter_subset _ _
  have b : B ⊆ D := filter_subset _ _
  have cost (i) (m : i ∈ D) : over1032 (R i) U T := ⟨lock i m,.inl (bad i m).1⟩
  have eight : A.card ≤ 6 := by
    refine le_trans (cap1078 A R U T hard.1 (fun _ m => sub _ (a m))
      (fun _ m _ h => dis (a m) (a h)) (fun _ m => cost _ (a m)) (list1078 T) ?_) ?_
    · intro i m
      exact code1078 (R i) U T hard (sub _ (a m)) (lock _ (a m)) (bad _ (a m)).1 (mem_filter.mp m).2
    exact card_image_le.trans (by rw [offDiag_card,hard.1])
  have nine : B.card ≤ 5 := by
    refine le_trans (cap1078 B R U T hard.1 (fun _ m => sub _ (b m))
      (fun _ m _ h => dis (b m) (b h)) (fun _ m => cost _ (b m)) _ ?_) (card1081 T hard)
    intro i m
    have exc := (bad i (b m)).1
    have z := (shared1027 (R i) U T hard.1 (lock i (b m)) exc.2.1).2.2 exc
    have no : (diffSet (R i) T).card ≠ 8 := (mem_filter.mp m).2
    exact nine1082 (R i) U T hard (sub _ (b m)) (lock _ (b m)) exc (by omega)
  have f : (∑ i ∈ A, fee1069 (R i) T)=A.card := by
    rw [sum_congr (show A=A from rfl) (f:=fun i => fee1069 (R i) T) (g:=fun _ => (1 : ℕ)) (fun i m =>
      if_pos (show (diffSet (R i) T).card=8 from (mem_filter.mp m).2))]
    simp
  have g : (∑ i ∈ B, fee1069 (R i) T)=B.card*3 := by
    rw [sum_congr (show B=B from rfl) (f:=fun i => fee1069 (R i) T) (g:=fun _ => (3 : ℕ)) (fun i m =>
      if_neg (show (diffSet (R i) T).card≠8 from (mem_filter.mp m).2)),sum_const,smul_eq_mul]
  rw [← sum_filter_add_sum_filter_not D p,f,g]
  omega

theorem triples1083 : layer983 n 3 := by
  intro V size budget
  exact layer1057 (reduce1070 bound1083) V size budget
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def starts (H : Finset G) (d : G) := H.filter fun x => x+d ∈ H

lemma relocate {H : Finset G} {f : G} (h : 2 < (starts H f).card) (x : G) :
    ∃ z ∈ H, z+f ∈ H ∧ z ≠ x ∧ z+f ≠ x := by
  by_contra! e
  have hs : starts H f ⊆ ({x, x-f} : Finset G) := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_filter.mp hz
    by_cases he : z = x
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert.mpr (.inr (mem_singleton.mpr ((eq_sub_iff_add_eq).mpr (e z ha hb he))))
  have hl := (card_le_card hs).trans (card_insert_le x {x-f})
  simp only [card_singleton] at hl
  omega

lemma overlap (H : Finset G) (a b : G) :
    (shift H a ∩ shift H b).card = (starts H (b-a)).card := by
  have eq : shift H a ∩ shift H b = shift (starts H (b-a)) a := by
    ext x
    simp [starts, add_assoc, add_sub_cancel]
  rw [eq,shift_size]

variable [Fintype G]

theorem triangle (H : Finset G) (a b : G) :
    3*H.card ≤ Fintype.card G + (starts H a).card + (starts H b).card +
      (starts H (b-a)).card := by
  have u := card_union_add_card_inter (shift H a) (shift H b)
  rw [overlap, shift_size, shift_size] at u
  have v := card_union_add_card_inter H (shift H a ∪ shift H b)
  have w := card_le_univ (H ∪ (shift H a ∪ shift H b))
  rw [inter_union_distrib_left] at v
  have z := card_union_le (H ∩ shift H a) (H ∩ shift H b)
  have eq (d : G) : H ∩ shift H d = starts H d := by ext; simp [starts]
  rw [eq,eq] at z v
  omega

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def loose (S : Finset G) (t : G) : Prop :=
  ∀ U ⊆ S, U.Nonempty → ∃ x ∈ U, x-t ∉ U

def chain (S : Finset G) (t : G) : Prop :=
  ∃ x ∈ S, (∀ y ∈ S, y ≠ x → y-t ∈ S)

lemma run {S : Finset G} {t : G} (hl : loose S t) (c : chain S t) :
    ∃ x, ∀ y, y ∈ S ↔ ∃ i : ℕ, i < S.card ∧ x+i•t = y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx,ch⟩ := c
    have hc := card_erase_add_one hx
    refine ⟨x, ?_⟩
    by_cases hn : (S.erase x).Nonempty
    · obtain ⟨a,ha,hna⟩ := hl _ (erase_subset x S) hn
      have first (b : G) (hb : b ∈ S.erase x) (hnb : b-t ∉ S.erase x) : b=x+t := by
        obtain ⟨hne,hm⟩ := mem_erase.mp hb
        apply sub_eq_iff_eq_add.mp
        by_contra he
        exact hnb (mem_erase.mpr ⟨he,ch b hm hne⟩)
      have fa := first a ha hna
      have ch' : chain (S.erase x) t := by
        refine ⟨a,ha,fun b hb hne => ?_⟩
        by_contra hh
        exact hne ((first b hb hh).trans fa.symm)
      obtain ⟨u,hu⟩ := ih _ (erase_ssubset hx)
        (fun U h => hl U (h.trans (erase_subset x S))) ch'
      have ue : u = a := by
        obtain ⟨i,hi,hei⟩ := (hu a).mp ha
        cases i with
        | zero => simpa using hei
        | succ i =>
          exfalso
          apply hna
          apply (hu _).mpr
          refine ⟨i,by omega,?_⟩
          rw [← hei,add_nsmul]
          simp [← add_assoc]
      subst u
      subst a
      intro y
      constructor
      · intro hy
        by_cases h : y=x
        · exact ⟨0,by omega,by simp [h]⟩
        obtain ⟨i,hi,e⟩ := (hu y).mp (mem_erase.mpr ⟨h,hy⟩)
        exact ⟨i+1,by omega, by rw [add_nsmul,one_nsmul,←e]; abel⟩
      · rintro ⟨i,hi,rfl⟩
        cases i with
        | zero => simpa using hx
        | succ i =>
          apply erase_subset x S
          apply (hu _).mpr
          exact ⟨i,by omega,by rw [add_nsmul,one_nsmul]; abel⟩
    · have hzero := not_nonempty_iff_eq_empty.mp hn
      rw [hzero,card_empty] at hc
      intro y
      constructor
      · intro hy
        have h : y=x := by
          by_contra he
          exact hn ⟨y,mem_erase.mpr ⟨he,hy⟩⟩
        exact ⟨0,by omega,by simp [h]⟩
      · rintro ⟨i,hi,rfl⟩
        have : i=0 := by omega
        simpa [this] using hx
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def cost (S H : Finset G) (d : G) := (hit S H d).card + (hit S H (-d)).card
def blocked (S H : Finset G) (d : G) : Prop :=
  ∀ u, (∀ x ∈ S, x+u ∈ H) → ∀ e, e=d ∨ e= -d →
    ∀ x ∈ S, x-e ∈ H → ∃ y ∈ S, y+u = x-e

lemma starts_neg (S : Finset G) (t : G) :
    (starts S (-t)).card = (starts S t).card := by
  have e := overlap S t 0
  have f := overlap S 0 t
  rw [inter_comm, zero_sub] at e
  rw [sub_zero] at f
  exact e.symm.trans f

lemma rich {S H : Finset G} {d : G} (h : S.card*2 ≤ cost S H d + 1)
    (hb : blocked S H d) :
    (∃ e, (e=d ∨ e= -d) ∧ ∀ x ∈ S, x+e ∈ H) ∧
    cost S H d ≤ S.card + (starts S (-(d+d))).card := by
  have l := hit_le S H d
  have r := hit_le S H (-d)
  unfold cost at *
  have aux (e : G) (he : e=d ∨ e= -d) (eq : (hit S H e).card = S.card) :
      (∀ x ∈ S, x+e ∈ H) ∧ (hit S H (-e)).card ≤ (starts S (-(d+d))).card := by
    have hh : hit S H e = S := eq_of_subset_of_card_le (filter_subset _ _) eq.ge
    have all (x) (hx : x ∈ S) := (mem_filter.mp (show x ∈ hit S H e from hh.symm ▸ hx)).2
    refine ⟨all, ?_⟩
    have hl : hit S H (-e) ⊆ starts S (-(e+e)) := by
      intro x hx
      obtain ⟨hs,hf⟩ := mem_filter.mp hx
      obtain ⟨y,hy,ey⟩ := hb e all e he x hs (by simpa [sub_eq_add_neg] using hf)
      exact mem_filter.mpr ⟨hs, (show x + -(e+e) = y by rw [←add_left_inj e, ey]; abel) ▸ hy⟩
    have hm := card_le_card hl
    rcases he with rfl|rfl
    · exact hm
    · rw [starts_neg]
      rw [show -(-d + -d) = d+d by abel] at hm; exact hm
  by_cases u : (hit S H d).card = S.card
  · obtain ⟨p,q⟩ := aux d (.inl rfl) u
    exact ⟨⟨d,.inl rfl,p⟩, by omega⟩
  · obtain ⟨p,q⟩ := aux (-d) (.inr rfl) (by omega)
    rw [neg_neg] at q
    exact ⟨⟨-d,.inr rfl,p⟩, by omega⟩

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
lemma segment_of_rich {S H : Finset G} {d : G}
    (hn : 2 ≤ S.card) (hl : loose S (d+d))
    (hb : blocked S H d) (hc : S.card*2 ≤ cost S H d + 1) :
    cost S H d + 1 = 2*S.card ∧
    ∃ x, ∀ y, y ∈ S ↔ ∃ i : ℕ, i < S.card ∧ x+i•(d+d) = y := by
  have hr := (rich hc hb).2
  obtain ⟨x,hx,hxx⟩ := hl S (fun _ h => h) (card_pos.mp (by omega))
  have hs : starts S (-(d+d)) ⊆ S.erase x := by
    intro y hy
    obtain ⟨hm,ht⟩ := mem_filter.mp hy
    refine mem_erase.mpr ⟨?_,hm⟩
    rintro rfl
    exact hxx (by simpa [sub_eq_add_neg] using ht)
  have hh := card_le_card hs
  have he := card_erase_add_one hx
  have eq := eq_of_subset_of_card_le hs (by omega)
  refine ⟨by omega,run hl ⟨x,hx,?_⟩⟩
  intro y hy hne
  have hz := mem_erase.mpr ⟨hne,hy⟩
  rw [←eq] at hz
  simpa [sub_eq_add_neg] using (mem_filter.mp hz).2

theorem unique_rich {S T H : Finset G} {d : G} (dis : Disjoint S T)
    (hs : 2 ≤ S.card) (hst : S.card ≤ T.card)
    (ls : loose S (d+d)) (lt : loose T (d+d))
    (bs : blocked S H d) (bt : blocked T H d)
    (cs : S.card*2 ≤ cost S H d + 1) (ct : T.card*2 ≤ cost T H d + 1) :
    False := by
  obtain ⟨_,x,xs⟩ := segment_of_rich hs ls bs cs
  obtain ⟨_,y,yt⟩ := segment_of_rich (hs.trans hst) lt bt ct
  obtain ⟨a,ha,sa⟩ := (rich cs bs).1
  obtain ⟨b,hb,tb⟩ := (rich ct bt).1
  have hx : x ∈ S := (xs _).mpr ⟨0,by omega,by simp⟩
  have hx' : x+(d+d) ∈ S := (xs _).mpr ⟨1,by omega,by simp⟩
  have hole : x+(d+d)-d ∈ H := by
    rcases ha with rfl|rfl
    · simpa [add_sub_assoc] using sa x hx
    · simpa [sub_eq_add_neg] using sa _ hx'
  have room (z) (hz : z ∈ S) : z+(y-x+b) ∈ H := by
    obtain ⟨i,hi,rfl⟩ := (xs z).mp hz
    rw [show x+i•(d+d)+(y-x+b) = y+i•(d+d)+b by abel]
    exact tb _ ((yt _).mpr ⟨i,by omega,rfl⟩)
  obtain ⟨z,hz,eq⟩ := bs _ room d (.inl rfl) _ hx' hole
  obtain ⟨i,hi,rfl⟩ := (xs z).mp hz
  have hy := (yt _).mpr ⟨i,hi.trans_le hst,rfl⟩
  apply disjoint_left.mp dis _ hy
  rcases hb with h|h <;> subst b
  · rw [show y+i•(d+d) = x by rw [←add_left_inj d]; convert eq using 1 <;> abel]
    exact hx
  · rw [show y+i•(d+d) = x+(d+d) by rw [←add_left_inj (-d)]; convert eq using 1 <;> abel]
    exact hx'
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
lemma hits (R : Finset (Finset G)) (H : Finset G) (e : G)
    (cover : ∀ x, x ∉ H → ∃ S ∈ R, x ∈ S)
    (fail : ∀ x ∈ H, x+e ∉ H) :
    H.card ≤ ∑ S ∈ R, (hit S H e).card := by
  have sub : shift H e ⊆ R.biUnion (fun S => hit S H e) := by
    intro x hx
    have h := (shift_mem _ _ _).mp hx
    obtain ⟨T,ht,xt⟩ := cover x (fun y => fail x y h)
    exact mem_biUnion.mpr ⟨T,ht,mem_filter.mpr ⟨xt,h⟩⟩
  rw [←shift_size H e]
  exact (card_le_card sub).trans card_biUnion_le

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def coversOrbit (S : Finset G) (t : G) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ i : ℕ, x + i • t = y

lemma full {S H : Finset G} {d : G} (hb : blocked S H d)
    (eq : 2*S.card ≤ cost S H d) :
    (∀ x ∈ S, x+d ∈ H) ∧ (∀ x ∈ S, x+(d+d) ∈ S) := by
  have h := (rich (by omega) hb).2
  rw [starts_neg] at h
  have r := hit_le S H (-d)
  unfold cost at *
  have a : hit S H d = S := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have b : starts S (d+d) = S := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  exact ⟨fun x hx => (mem_filter.mp (show x ∈ hit S H d by rwa [a])).2,
    fun x hx => (mem_filter.mp (show x ∈ starts S (d+d) by rwa [b])).2⟩

lemma unique_full {S T H : Finset G} {d : G} (dis : Disjoint S T)
    (hs : S.Nonempty) (ht : T.Nonempty)
    (runS : coversOrbit S (d+d))
    (bs : blocked S H d) (bt : blocked T H d)
    (cs : 2*S.card ≤ cost S H d) (ct : 2*T.card ≤ cost T H d) : False := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  obtain ⟨st,cl⟩ := full bt ct
  have shiftST (z : G) (hz : z ∈ S) : z+(y-x) ∈ T := by
    obtain ⟨i,rfl⟩ := runS x hx z hz
    rw [show x+i•(d+d)+(y-x) = y+i•(d+d) by abel]
    clear hz
    induction i with
    | zero => simpa using hy
    | succ i ih =>
      rw [add_nsmul,one_nsmul,←add_assoc]
      exact cl _ ih
  have place (z : G) (hz : z ∈ S) : z+(y-x+d) ∈ H := by
    rw [←add_assoc]
    exact st _ (shiftST z hz)
  obtain ⟨z,hz,he⟩ := bs _ place (-d) (.inr rfl) x hx
    (by simpa using (full bs cs).1 x hx)
  rw [sub_neg_eq_add,←add_assoc] at he
  exact disjoint_left.mp dis hx (add_right_cancel he ▸ shiftST z hz)
end Gap

namespace Gap
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def line36 (d : G) (S : Finset G) := ∃ x, S = {x,x+d}

lemma slide36 {S H : Finset G} {d : G} (gap : line36 d S)
    (third : d+d+d ≠ 0) (dis : Disjoint S H)
    (lock : ∀ t : G, (∀ x ∈ S, x+t ∈ H ∪ S) → ∀ y : G,
      y ∈ H ∪ S → y+d ∈ H ∪ S → y ∈ shift S (-t) ∨ y+d ∈ shift S (-t)) :
    cost S H d ≤ 1 := by
  obtain ⟨x,rfl⟩ := gap
  have dn : d ≠ 0 := by intro h; simp [h] at third
  have xn : x ∉ H := disjoint_left.mp dis (by simp)
  have yn : x+d ∉ H := disjoint_left.mp dis (by simp)
  have lo : hit {x,x+d} H (-d) ⊆ {x} := by
    intro w hw
    obtain ⟨e,h⟩ := mem_filter.mp hw
    rcases mem_insert.mp e with rfl|e
    · simp
    rw [mem_singleton.mp e] at h
    simp [xn] at h
  have up : hit {x,x+d} H d ⊆ {x+d} := by
    intro w hw
    obtain ⟨e,h⟩ := mem_filter.mp hw
    rcases mem_insert.mp e with rfl|e
    · contradiction
    exact e
  have bot := card_le_card lo
  have top := card_le_card up
  rw [card_singleton] at bot top
  by_contra! h
  unfold cost at h
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (hit {x,x+d} H d).card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (hit {x,x+d} H (-d)).card by omega)
  have right := (mem_filter.mp ha).2
  have left := (mem_filter.mp hb).2
  rw [mem_singleton.mp (up ha)] at right
  rw [mem_singleton.mp (lo hb)] at left
  have fits (w : G) (hw : w ∈ ({x,x+d} : Finset G)) :
      w + -d ∈ H ∪ ({x,x+d} : Finset G) := by
    rcases mem_insert.mp hw with rfl|e
    · exact mem_union_left _ left
    rw [mem_singleton.mp e]
    simp
  have bad := lock (-d) fits (x+d) (by simp) (mem_union_left _ right)
  simp only [neg_neg,shift_mem,mem_insert,mem_singleton] at bad
  rcases bad with (h|h)|(h|h)
  · exact xn (h ▸ right)
  · exact yn (h ▸ right)
  · apply third
    apply add_left_cancel (a:=x)
    simpa only [add_assoc,add_zero] using h
  · have eq := add_right_cancel h
    exact xn (eq ▸ right)

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma slide_even36 {S H : Finset G} {d : G} (loop : ∀ x ∈ S, x+(d+d) ∈ S) :
    ∃ t, cost S H d = 2*t := by
  let f (x : G) := x+(d+d)
  have ss : S.image f = S := eq_of_subset_of_card_le
    (image_subset_iff.mpr loop) (card_image_of_injective S
      (show Function.Injective f from fun _ _ h => add_right_cancel h)).ge
  have eq : (hit S H d).image f = hit S H (-d) := by
    ext x
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      obtain ⟨hs,he⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨loop z hs,by simpa [f,add_assoc] using he⟩
    · intro h
      obtain ⟨hs,he⟩ := mem_filter.mp h
      rw [← ss] at hs
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,by simpa [f,add_assoc] using he⟩,rfl⟩
  refine ⟨(hit S H d).card,?_⟩
  rw [cost,←eq,card_image_of_injective _ (show Function.Injective f from
    fun _ _ h => add_right_cancel h),two_mul]

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def wide216 (t : G) (k : ℕ) : Prop :=
  ∀ U : Finset G, U.Nonempty → (∀ x ∈ U, x+t ∈ U) → k ≤ U.card

theorem wide_of_inj216 {t : G} {k : ℕ}
    (inj : Function.Injective (fun i : Fin k => i.val • t)) : wide216 t k := by
  rintro U ⟨x,hx⟩ step
  have inside (i : ℕ) : x+i•t ∈ U := by
    induction i with
    | zero => simpa
    | succ i ih => simpa only [succ_nsmul, ← add_assoc] using step _ ih
  have sub : (univ.image fun i : Fin k => x+i.val•t) ⊆ U := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact inside _
  have bound := card_le_card sub
  rw [card_image_of_injective _ (fun _ _ h => inj (add_left_cancel h)),
      card_univ,Fintype.card_fin] at bound
  exact bound

theorem backwards216 {t : G} {U : Finset G} (step : ∀ x ∈ U, x+t ∈ U) :
    ∀ x ∈ U, x-t ∈ U := by
  have eq : U.image (fun x => x+t) = U := eq_of_subset_of_card_le
    (image_subset_iff.mpr step) (card_image_of_injective U
      (show Function.Injective (fun x => x+t) from fun _ _ h => add_right_cancel h)).ge
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (eq.symm ▸ hx : x ∈ U.image (fun x => x+t))
  simpa

theorem small216 {k : ℕ} {S H : Finset G} {d : G} (wide : wide216 (d+d) k)
    (bound : S.card ≤ k) :
    loose S (d+d) ∨ ∃ t, cost S H d = 2*t := by
  by_cases h : loose S (d+d)
  · exact Or.inl h
  unfold loose at h
  push Not at h
  obtain ⟨U,sub,ne,cl⟩ := h
  have back := backwards216 (t := -(d+d)) (U := U)
    (fun x hx => by simpa [sub_eq_add_neg] using cl x hx)
  simp only [sub_neg_eq_add] at back
  have eq := eq_of_subset_of_card_le sub (bound.trans (wide U ne back))
  subst U
  exact Or.inr (slide_even36 back)

theorem medium216 {k : ℕ} {t : G} {S : Finset G} (wide : wide216 t k)
    (bound : S.card < 2*k) (step : ∀ x ∈ S, x+t ∈ S) : coversOrbit S t := by
  classical
  intro x hx y hy
  let A := S.filter fun z => ∃ j : ℕ, x+j•t = z
  have sub : A ⊆ S := filter_subset _ _
  have ne : A.Nonempty := ⟨x,mem_filter.mpr ⟨hx,0,by simp⟩⟩
  have next : ∀ z ∈ A, z+t ∈ A := by
    intro z hz
    obtain ⟨hs,j,hj⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨step z hs,j+1,by rw [succ_nsmul,← add_assoc,hj]⟩
  by_contra fail
  have other : (S \ A).Nonempty :=
    ⟨y,mem_sdiff.mpr ⟨hy,fun h => fail (mem_filter.mp h).2⟩⟩
  have rest : ∀ z ∈ S \ A, z+t ∈ S \ A := by
    intro z hz
    obtain ⟨hz,no⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨step z hz,fun h => no (by simpa using backwards216 next _ h)⟩
  have ha := wide A ne next
  have hb := wide _ other rest
  rw [card_sdiff_of_subset sub] at hb
  omega

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
lemma separate931 {S T H : Finset G} {d : G} (dis : Disjoint S T)
    (hs : 2 ≤ S.card) (ht : T.Nonempty)
    (ls : loose S (d+d)) (bs : blocked S H d) (bt : blocked T H d)
    (cs : S.card*2 ≤ cost S H d + 1) (ct : 2*T.card ≤ cost T H d) : False := by
  obtain ⟨_,x,xs⟩ := segment_of_rich hs ls bs cs
  obtain ⟨y,hy⟩ := ht
  obtain ⟨st,cl⟩ := full bt ct
  have shiftST (z : G) (hz : z ∈ S) : z+(y-x) ∈ T := by
    obtain ⟨i,hi,rfl⟩ := (xs z).mp hz
    rw [show x+i•(d+d)+(y-x) = y+i•(d+d) by abel]
    clear hz xs hi
    induction i with
    | zero => simpa using hy
    | succ i ih =>
      rw [add_nsmul,one_nsmul,←add_assoc]
      exact cl _ ih
  have room (z : G) (hz : z ∈ S) : z+(y-x+d) ∈ H := by
    rw [←add_assoc]
    exact st _ (shiftST z hz)
  have hx : x ∈ S := (xs _).mpr ⟨0,by omega,by simp⟩
  have hx' : x+(d+d) ∈ S := (xs _).mpr ⟨1,by omega,by simp⟩
  have hole : x+d ∈ H := by
    obtain ⟨a,ha,sa⟩ := (rich cs bs).1
    rcases ha with rfl|rfl
    · exact sa x hx
    · simpa [add_assoc] using sa _ hx'
  obtain ⟨z,hz,he⟩ := bs _ room (-d) (.inr rfl) x hx (by simpa using hole)
  rw [sub_neg_eq_add,←add_assoc] at he
  exact disjoint_left.mp dis hx (add_right_cancel he ▸ shiftST z hz)

theorem loss931 (R : Finset (Finset G)) (H : Finset G) (d : G)
    (c : Finset G → ℕ)
    (zero : ∀ S ∈ R, c S = 0 → loose S (d+d) ∨ ∃ t, cost S H d = 2*t)
    (one : ∀ S ∈ R, c S ≤ 1 → (∀ x ∈ S, x+(d+d) ∈ S) → coversOrbit S (d+d))
    (cover : ∀ x, x ∉ H → ∃ S ∈ R, x ∈ S)
    (dis : ∀ S ∈ R, ∀ T ∈ R, S ≠ T → Disjoint S T)
    (sz : ∀ S ∈ R, 2 ≤ S.card)
    (fail : ∀ x ∈ H, x+d ∉ H)
    (locked : ∀ S ∈ R, blocked S H d)
    (loss : Finset G → ℕ) (boundLoss : ∀ S ∈ R, 0 < loss S → cost S H d + loss S ≤ 2) :
    2*H.card + (∑ S ∈ R, loss S) ≤ 2*(∑ S ∈ R, (S.card-1)) + (∑ S ∈ R, c S) + 2 := by
  classical
  let E := R.filter (fun S => loose S (d+d) ∧ S.card*2 ≤ cost S H d + 1)
  have he : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro S hs T ht
    obtain ⟨s,ls,cs⟩ := mem_filter.mp hs
    obtain ⟨t,lt,ct⟩ := mem_filter.mp ht
    by_contra h
    rcases le_total S.card T.card with p|p
    · exact unique_rich (dis S s T t h) (sz S s) p ls lt (locked S s) (locked T t) cs ct
    · exact unique_rich (dis T t S s (Ne.symm h)) (sz T t) p lt ls (locked T t) (locked S s) ct cs

  let F := R.filter (fun S => c S ≤ 1 ∧ 2*S.card ≤ cost S H d)
  have hf : F.card ≤ 1 := by
    apply card_le_one.mpr
    intro S hs T ht
    obtain ⟨s,ls,cs⟩ := mem_filter.mp hs
    obtain ⟨t,_,ct⟩ := mem_filter.mp ht
    by_contra h
    apply unique_full (dis S s T t h) _ _ (one S s ls (full (locked S s) cs).2)
      (locked S s) (locked T t) cs ct
    · exact card_pos.mp (lt_of_lt_of_le (by decide) (sz S s))
    · exact card_pos.mp (lt_of_lt_of_le (by decide) (sz T t))
  have lo : H.card+H.card ≤ ∑ S ∈ R, cost S H d := by
    unfold cost
    rw [sum_add_distrib]
    refine Nat.add_le_add (hits R H d cover fail) (hits R H (-d) cover ?_)
    intro x hx h
    exact fail _ h (by simpa)

  have up : ∑ S ∈ R, (cost S H d + loss S) ≤ ∑ S ∈ R,
      (2*(S.card-1) + c S +
      (if loose S (d+d) ∧ S.card*2 ≤ cost S H d + 1 then 1 else 0) +
      (if c S ≤ 1 ∧ 2*S.card ≤ cost S H d then 2 else 0)) := by
    refine sum_le_sum fun S h => ?_
    have sn := sz S h
    by_cases paid : 0 < loss S
    · have hsmall := boundLoss S h paid
      omega
    rw [Nat.eq_zero_of_not_pos paid,add_zero]
    have bound : cost S H d ≤ 2*S.card := by
      unfold cost
      have := hit_le S H d
      have := hit_le S H (-d)
      omega
    by_cases z : c S = 0
    · rcases zero S h z with l|⟨t,even⟩
      swap
      · split <;> split <;> omega
      have a : cost S H d < 2*S.card := by
        by_contra! q
        have := (segment_of_rich sn l (locked S h) (by omega)).1
        omega
      split <;> split <;> simp_all only [true_and] <;> omega
    · split <;> split <;> omega
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_one, Nat.cast_id] at up
  have pair : E.card=0 ∨ F.card=0 := by
    by_contra! h
    obtain ⟨S,hs⟩ := card_pos.mp (Nat.pos_of_ne_zero h.1)
    obtain ⟨T,ht⟩ := card_pos.mp (Nat.pos_of_ne_zero h.2)
    obtain ⟨s,ls,cs⟩ := mem_filter.mp hs
    obtain ⟨t,_,ct⟩ := mem_filter.mp ht
    by_cases e : S=T
    · subst T
      have := (segment_of_rich (sz S s) ls (locked S s) cs).1
      omega
    exact separate931 (dis S s T t e) (sz S s) (card_pos.mp (by have := sz T t; omega))
      ls (locked S s) (locked T t) cs ct
  unfold E F at pair
  unfold E at he
  unfold F at hf
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma edge1086 (T U : Finset (Fin n)) (x d : Fin n) (line : T={x,x+d})
    (fail : ∀ a, a ∈ diffSet U T) : ∀ y ∈ Uᶜ, y+d ∉ Uᶜ := by
  intro y m q
  obtain ⟨z,w,p⟩ := in_diff.mp (fail (y-x))
  simp only [line,mem_insert,mem_singleton] at w
  rcases w with rfl|rfl
  · exact (mem_compl.mp m) (by rwa [sub_add_cancel] at p)
  exact (mem_compl.mp q) (by rwa [show y-x+(x+d)=y+d by abel] at p)

lemma block1086 (S U T : Finset (Fin n)) (x d : Fin n) (line : T={x,x+d})
    (lock : tight S (U \ S) T) (sub : S ⊆ U) : blocked S Uᶜ d := by
  intro u room e he z mz h
  have cap (y) (m : y ∈ S) : y+u ∉ U \ S :=
    fun p => mem_compl.mp (room y m) (mem_sdiff.mp p).1
  have use (a : Fin n) (eq : ∀ v ∈ T, a+v=z ∨ a+v=z-e) : ∃ y ∈ S, y+u=z-e := by
    have away (v) (mv : v ∈ T) : a+v ∉ U \ S := by
      intro p
      obtain ⟨m,q⟩ := mem_sdiff.mp p
      rcases eq v mv with r|r
      · exact q (by rwa [r])
      exact mem_compl.mp h (by rwa [r] at m)
    obtain ⟨v,mv,y,my,r⟩ := lock u cap a away
    refine ⟨y,my,?_⟩
    rw [← r]
    exact (eq v mv).resolve_left (fun g => mem_compl.mp (room y my) (by rw [← r,g];exact sub mz))
  rcases he with rfl|rfl
  · apply use (z-e-x)
    intro v mv
    simp only [line,mem_insert,mem_singleton] at mv
    rcases mv with rfl|rfl
    · right;abel
    left;abel
  apply use (z-x)
  intro v mv
  simp only [line,mem_insert,mem_singleton] at mv
  rcases mv with rfl|rfl
  · left;abel
  right;abel
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def toll1087 (k j : ℕ) := if j ≤ k then 0 else if j < 2*k then 1 else 2
def wt1087 (k j : ℕ) := if j ≤ 1 then 0 else 4*j-2+toll1087 k j
def deficit1087 (H : Finset (Fin n)) (d : Fin n) (S : Finset (Fin n)) :=
  if S.card=2 then 2-cost S H d else 0

lemma loss1087 (R : Finset (Finset (Fin n))) (U T : Finset (Fin n)) (x d : Fin n) (line : T={x,x+d})
    (fail : ∀ a, a ∈ diffSet U T) (lock : ∀ S ∈ R, tight S (U \ S) T)
    (size : ∀ S ∈ R, 2 ≤ S.card) (sub : ∀ S ∈ R, S ⊆ U)
    (cover : ∀ z ∈ U, ∃ S ∈ R, z ∈ S)
    (dis : ∀ S ∈ R, ∀ P ∈ R, S ≠ P → Disjoint S P)
    (k : ℕ) (wide : wide216 (d+d) k) :
    2*n + (∑ S ∈ R, deficit1087 Uᶜ d S) ≤ (∑ S ∈ R, wt1087 k S.card) + 2 := by
  let c := fun S : Finset (Fin n) => toll1087 k S.card
  have zero : ∀ S ∈ R, c S = 0 → loose S (d+d) ∨ ∃ t, cost S Uᶜ d = 2*t := by
    intro S _ h
    apply small216 wide
    unfold c toll1087 at h
    split_ifs at h; omega
  have one : ∀ S ∈ R, c S ≤ 1 → (∀ z ∈ S, z+(d+d) ∈ S) → coversOrbit S (d+d) := by
    intro S m h
    apply medium216 wide
    have := size S m
    unfold c toll1087 at h
    split_ifs at h <;> omega
  have l := loss931 R Uᶜ d c zero one (fun z m => cover z (by simpa using m))
    dis size (edge1086 T U x d line fail)
    (fun S m => block1086 S U T x d line (lock S m) (sub S m))
    (deficit1087 Uᶜ d) (by intro S _ h;unfold deficit1087 at *;split_ifs at * <;> omega)
  have pay : (∑ S ∈ R, wt1087 k S.card) =
      2*(∑ S ∈ R, S.card) + 2*(∑ S ∈ R, (S.card-1)) + ∑ S ∈ R, c S := by
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun S m => ?_
    have := size S m
    unfold wt1087 c
    split <;> omega
  have cap : U.card ≤ ∑ S ∈ R, S.card :=
    (card_le_card (show U ⊆ R.biUnion id from fun z m => mem_biUnion.mpr (cover z m))).trans
      card_biUnion_le
  have eq := card_add_card_compl U
  rw [Fintype.card_fin] at eq
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*} [DecidableEq I]

theorem obstruction1088 (V : I → Finset (Fin n)) (A : Finset I) (w : I → Fin n)
    (ok : placed V A w) (large : ∀ i ∈ A, 2 ≤ (V i).card) (t : I)
    (no : ¬∃ g, placed V (insert t A) g)
    (x d : Fin n) (line : V t={x,x+d}) (k : ℕ) (wide : wide216 (d+d) k) :
    2*n + (∑ i ∈ A, deficit1087 (used981 V A w)ᶜ d (shift (V i) (w i))) ≤
      (∑ i ∈ A, wt1087 k (V i).card) + 2 := by
  let R := fun i => shift (V i) (w i)
  let U := used981 V A w
  have eq (i) : (R i).card=(V i).card := shift_size _ _
  have sub (i) (m : i ∈ A) : R i ⊆ U := fun _ p => mem_biUnion.mpr ⟨i,m,p⟩
  have inj : Set.InjOn R A := by
    intro i m j p e
    by_contra ne
    obtain ⟨y,h⟩ := card_pos.mp (show 0 < (R i).card by rw [eq];have := large i m;omega)
    exact disjoint_left.mp (ok i m j p ne) h (show y ∈ R j by rwa [← e])
  obtain ⟨fail,lock⟩ := stuck981 V A w ok t no
  have z := loss1087 (A.image R) U (V t) x d line fail
    (by rintro S h;obtain ⟨i,m,rfl⟩ := mem_image.mp h;exact lock i m)
    (by rintro S h;obtain ⟨i,m,rfl⟩ := mem_image.mp h;rw [eq];exact large i m)
    (by rintro S h;obtain ⟨i,m,rfl⟩ := mem_image.mp h;exact sub i m)
    (by intro y h;obtain ⟨i,m,p⟩ := mem_biUnion.mp h;exact ⟨R i,mem_image_of_mem _ m,p⟩)
    (by
      intro S h P g ne
      obtain ⟨i,m,rfl⟩ := mem_image.mp h
      obtain ⟨j,p,rfl⟩ := mem_image.mp g
      exact ok i m j p (fun e => ne (congrArg R e))) k wide
  rw [sum_image inj,sum_image inj] at z
  simp only [eq] at z
  exact z

lemma ordinary1088 (j : ℕ) : wt1087 5 j = wt944 j := by
  unfold wt1087 toll1087 wt944
  split_ifs <;> omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def cell1089 (k : ℕ) (z : Fin n) (S : Finset (Fin n)) := S.filter fun y => k • y=z

lemma sum1089 (S : Finset (Fin n)) (k : ℕ) : ∑ z, (cell1089 k z S).card=S.card := by
  simp only [cell1089,card_filter]
  rw [sum_comm]
  simp

lemma cellCap1089 (k : ℕ) (pos : 0 < k) (z : Fin n) :
    (cell1089 k z univ).card ≤ k := by
  let C := cell1089 k z univ
  rcases C.eq_empty_or_nonempty with h|⟨x,m⟩
  · change C.card ≤ k
    simp [h]
  have sub : shift C x ⊆ kernel974 n k := by
    intro w mw
    obtain ⟨y,p,rfl⟩ := mem_image.mp mw
    exact mem_filter.mpr ⟨mem_univ _,by rw [smul_sub,(mem_filter.mp p).2,(mem_filter.mp m).2,sub_self]⟩
  simpa using (card_le_card sub).trans (small974 _ pos)

lemma tile1089 (k : ℕ) (z : Fin n) (S : Finset (Fin n)) (h : rigid975 S k)
    (m : (cell1089 k z S).Nonempty) : cell1089 k z S=S := by
  obtain ⟨x,mx⟩ := m
  obtain ⟨a,b⟩ := mem_filter.mp mx
  refine filter_true_of_mem fun y my => ?_
  have e := h y my x a
  rwa [smul_sub,b,sub_eq_zero] at e

lemma local1089 (U : Finset (Fin n)) (d : Fin n) (fail : ∀ y ∈ Uᶜ, y+d ∉ Uᶜ)
    (k : ℕ) (kd : k • d=0) (z : Fin n) :
    cell1089 k z univ ⊆ cell1089 k z U ∪ shift (cell1089 k z U) d := by
  intro y m
  have h := (mem_filter.mp m).2
  by_cases p : y ∈ U
  · exact mem_union_left _ (mem_filter.mpr ⟨p,h⟩)
  exact mem_union_right _ ((shift_mem _ _ _).mpr (mem_filter.mpr
    ⟨by simpa using fail y (mem_compl.mpr p),by rw [smul_add,h,kd,add_zero]⟩))

lemma full1089 (U : Finset (Fin n)) (d : Fin n) (fail : ∀ y ∈ Uᶜ, y+d ∉ Uᶜ)
    (k : ℕ) (kd : k • d=0) (z : Fin n)
    (S : Finset (Fin n)) (size : S.card=2) (eq : cell1089 k z U=S)
    (four : (cell1089 k z univ).card=4) : 2*S.card ≤ cost S Uᶜ d := by
  have l := local1089 U d fail k kd z
  rw [eq] at l
  have le := card_le_card l
  have h := card_union_add_card_inter S (shift S d)
  rw [shift_size] at h
  have e : Disjoint S (shift S d) := disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (by omega))
  have a : hit S Uᶜ d=S := by
    apply filter_true_of_mem
    intro x m
    apply mem_compl.mpr
    intro p
    have w := (mem_filter.mp (show x ∈ cell1089 k z U by rwa [eq])).2
    apply disjoint_left.mp e m
    rw [shift_mem,← eq]
    exact mem_filter.mpr ⟨p,by rw [smul_add,w,kd,add_zero]⟩
  have b : hit S Uᶜ (-d)=S := by
    apply filter_true_of_mem
    intro x m
    apply mem_compl.mpr
    intro p
    have w := (mem_filter.mp (show x ∈ cell1089 k z U by rwa [eq])).2
    apply disjoint_left.mp e (show x+ -d ∈ S by
      rw [← eq];exact mem_filter.mpr ⟨p,by rw [smul_add,w,smul_neg,kd,neg_zero,add_zero]⟩)
    simpa using m
  rw [cost,a,b,two_mul]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

def cheap1090 (d : Fin n) (U S : Finset (Fin n)) :=
  S.card=2 ∧ ¬(d+d ≠ 0 ∧ 2*S.card ≤ cost S Uᶜ d)

def multiplier1090 (d : Fin n) (U S : Finset (Fin n)) :=
  if S.card=2 ∧ ¬(d+d ≠ 0 ∧ 2*S.card ≤ cost S Uᶜ d) then 1 else 2

lemma price1090 (A : Finset I) (R : I → Finset (Fin n)) (U : Finset (Fin n))
    (cover : ∀ y ∈ U, ∃ i ∈ A, y ∈ R i) (sub : ∀ i ∈ A, R i ⊆ U)
    (d : Fin n) (fail : ∀ y ∈ Uᶜ, y+d ∉ Uᶜ) (k : ℕ) (kd : k • d=0)
    (shape : k=2 ∨ (k=4 ∧ d+d ≠ 0))
    (same : ∀ i ∈ A, (R i).card=2 → rigid975 (R i) k) (z : Fin n) :
    (cell1089 k z univ).card ≤ ∑ i ∈ A, multiplier1090 d U (R i)*(cell1089 k z (R i)).card := by
  classical
  let C := cell1089 k z univ
  let P := fun i => cell1089 k z (R i)
  let f := fun i => multiplier1090 d U (R i)*(P i).card
  have cap : C.card ≤ k := cellCap1089 _ (by omega) z
  have localCover (y) (m : y ∈ cell1089 k z U) : ∃ i ∈ A, y ∈ P i := by
    obtain ⟨p,h⟩ := mem_filter.mp m
    obtain ⟨i,u,v⟩ := cover y p
    exact ⟨i,u,mem_filter.mpr ⟨v,h⟩⟩
  have lower (i) (m : i ∈ A) (p : (P i).Nonempty) : 2 ≤ f i := by
    unfold f multiplier1090
    split
    next h =>
      have e : P i=R i := tile1089 _ _ _ (same i m h.1) p
      rw [e,h.1]
    have := card_pos.mpr p
    omega
  by_cases h : ∃ i ∈ A, (P i).Nonempty ∧ cheap1090 d U (R i)
  swap
  · have l := (card_le_card (local1089 U d fail k kd z)).trans (card_union_le _ _)
    rw [shift_size,← two_mul] at l
    have w : (cell1089 k z U).card ≤ ∑ i ∈ A, (P i).card :=
      (card_le_card (show cell1089 k z U ⊆ A.biUnion P from fun y m =>
        mem_biUnion.mpr (localCover y m))).trans card_biUnion_le
    refine l.trans ((Nat.mul_le_mul_left 2 w).trans ?_)
    rw [mul_sum]
    refine sum_le_sum fun i m => ?_
    change 2*(P i).card ≤ multiplier1090 d U (R i)*(P i).card
    unfold multiplier1090
    rcases (P i).eq_empty_or_nonempty with e|p
    · simp [e]
    unfold cheap1090 at h
    rw [if_neg (fun g => h ⟨i,m,p,g⟩)]
  obtain ⟨i,m,p,bad⟩ := h
  have eq : P i=R i := tile1089 _ _ _ (same i m bad.1) p
  have a := lower i m p
  change C.card ≤ ∑ j ∈ A, f j
  by_contra! no
  have l := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) m
  have q : k=4 ∧ d+d ≠ 0 := shape.resolve_left (by omega)
  have four : C.card=4 := by
    have r := torsion974 C d (by
      intro y my
      exact mem_filter.mpr ⟨mem_univ _,by rw [smul_add,(mem_filter.mp my).2,kd,add_zero]⟩)
    by_contra e
    rw [show C.card=3 by omega] at r
    rw [q.1,show (4:ℕ)=3+1 by decide,succ_nsmul,r,zero_add] at kd
    exact q.2 (by rw [kd,zero_add])
  have only : cell1089 k z U=R i := by
    refine Subset.antisymm ?_ ?_
    · intro y my
      obtain ⟨j,mj,b⟩ := localCover y my
      by_cases e : j=i
      · rwa [e,eq] at b
      have g := lower j mj ⟨y,b⟩
      have u := sum_le_sum_of_subset (f:=f) (insert_subset mj (singleton_subset_iff.mpr m))
      rw [sum_insert (by simp [e]),sum_singleton] at u
      omega
    intro y my
    exact mem_filter.mpr ⟨sub i m my,(mem_filter.mp (show y ∈ P i by rwa [eq])).2⟩
  exact bad.2 ⟨q.2,full1089 U d fail k kd z _ bad.1 only four⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma orbit1091 (S H : Finset (Fin n)) (d : Fin n) (size : S.card=2)
    (ne : d+d ≠ 0) (lock : blocked S H d) (high : 2*S.card ≤ cost S H d) :
    coversOrbit S (d+d) := by
  intro x m y p
  have a : x+(d+d) ≠ x := by simpa using ne
  have eq : S={x,x+(d+d)} := (eq_of_subset_of_card_le
    (insert_subset m (singleton_subset_iff.mpr ((full lock high).2 x m)))
    (by simp [size,a.symm])).symm
  rw [eq,mem_insert,mem_singleton] at p
  rcases p with e|e
  · exact ⟨0,by simp [e]⟩
  exact ⟨1,by simpa using e.symm⟩

theorem short1091 (A : Finset I) (R : I → Finset (Fin n)) (U : Finset (Fin n))
    (cover : ∀ y ∈ U, ∃ i ∈ A, y ∈ R i) (sub : ∀ i ∈ A, R i ⊆ U)
    (dis : Set.PairwiseDisjoint (A : Set I) R) (size : ∀ i ∈ A, 2 ≤ (R i).card)
    (d : Fin n) (fail : ∀ y ∈ Uᶜ, y+d ∉ Uᶜ) (k : ℕ) (kd : k • d=0)
    (shape : k=2 ∨ (k=4 ∧ d+d ≠ 0)) (lock : ∀ i ∈ A, blocked (R i) Uᶜ d)
    (same : ∀ i ∈ A, (R i).card=2 → rigid975 (R i) k) :
    n ≤ (∑ i ∈ A, 2*(big953 (R i).card+pair953 (R i).card))+2 := by
  classical
  let F := A.filter fun i => (R i).card=2 ∧ d+d ≠ 0 ∧ 2*(R i).card ≤ cost (R i) Uᶜ d
  have single : F.card ≤ 1 := by
    refine card_le_one.mpr fun i m j p => ?_
    obtain ⟨a,x,ne,u⟩ := mem_filter.mp m
    obtain ⟨b,y,_,v⟩ := mem_filter.mp p
    by_contra e
    exact unique_full (dis a b e) (card_pos.mp (by omega)) (card_pos.mp (by omega))
      (orbit1091 _ _ _ x ne (lock i a) u) (lock i a) (lock j b) u v
  have sum := sum_le_sum (s:=univ) (fun z _ => price1090 A R U cover sub d fail k kd shape same z)
  rw [sum1089,card_univ,Fintype.card_fin,sum_comm] at sum
  simp only [← mul_sum,sum1089] at sum
  have point (i) (m : i ∈ A) :
      multiplier1090 d U (R i)*(R i).card ≤ 2*(big953 (R i).card+pair953 (R i).card) +
        (if i ∈ F then 2 else 0) := by
    have := size i m
    simp only [multiplier1090,big953,pair953,F,mem_filter,m,true_and]
    split_ifs <;> omega
  have q := sum.trans (sum_le_sum point)
  have ss : F ⊆ A := filter_subset _ _
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ss,sum_const,smul_eq_mul] at q
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma pair1092 (S : Finset (Fin n)) (size : S.card=2) : ∃ x d, S={x,x+d} ∧ d ≠ 0 := by
  obtain ⟨x,y,h,rfl⟩ := card_eq_two.mp size
  exact ⟨x,y-x,by rw [add_sub_cancel],sub_ne_zero.mpr h.symm⟩

lemma last1092 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n))
    (some : ∃ t ∈ A, (V t).card=2) (same : ∀ i ∈ A, (V i).card=2 → rigid975 (V i) 4) :
    ∃ t ∈ A, (V t).card=2 ∧ ∃ x d k, V t={x,x+d} ∧ k • d=0 ∧
      (k=2 ∨ (k=4 ∧ d+d ≠ 0)) ∧ ∀ i ∈ A, (V i).card=2 → rigid975 (V i) k := by
  by_cases all : ∀ i ∈ A, (V i).card=2 → rigid975 (V i) 2
  · obtain ⟨t,m,size⟩ := some
    obtain ⟨x,d,line,_⟩ := pair1092 _ size
    have e := all t m size (x+d) (by simp [line]) x (by simp [line])
    rw [add_sub_cancel_left] at e
    exact ⟨t,m,size,x,d,2,line,e,.inl rfl,all⟩
  push Not at all
  obtain ⟨t,m,size,no⟩ := all
  obtain ⟨x,d,line,_⟩ := pair1092 _ size
  have e := same t m size (x+d) (by simp [line]) x (by simp [line])
  rw [add_sub_cancel_left] at e
  refine ⟨t,m,size,x,d,4,line,e,.inr ⟨rfl,?_⟩,same⟩
  intro z
  apply no
  intro u mu v mv
  simp only [line,mem_insert,mem_singleton] at mu mv
  rw [smul_sub]
  rcases mu with rfl|rfl <;> rcases mv with rfl|rfl <;> simp [smul_add,two_smul,z]

theorem first1092 (V : Fin n → Finset (Fin n))
    (budget : budget953 (fun x => (V x).card))
    (base : ∃ w, placed V (univ.filter fun i => 3 ≤ (V i).card) w)
    (L : Finset (Fin n)) (large : ∀ i ∈ L, 2 ≤ (V i).card)
    (same : ∀ i ∈ L, (V i).card=2 → rigid975 (V i) 4) : ∃ g, placed V L g := by
  classical
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    by_cases h : ∃ t ∈ L, (V t).card=2
    swap
    · obtain ⟨w,ok⟩ := base
      have sub (i) (m : i ∈ L) : i ∈ univ.filter fun x => 3 ≤ (V x).card :=
        mem_filter.mpr ⟨mem_univ _,by have := large i m;have : (V i).card ≠ 2 := fun e => h ⟨i,m,e⟩;omega⟩
      exact ⟨w,fun i m j p => ok i (sub i m) j (sub j p)⟩
    obtain ⟨t,m,size,x,d,k,line,kd,shape,prev⟩ := last1092 V L h same
    let A := L.erase t
    obtain ⟨w,ok⟩ := ih A (erase_ssubset m) (fun i a => large i (mem_of_mem_erase a))
      (fun i a => same i (mem_of_mem_erase a))
    by_contra no
    have z : ¬∃ g, placed V (insert t A) g := by rwa [show A=L.erase t from rfl,insert_erase m]
    obtain ⟨fail,lock⟩ := stuck981 V A w ok t z
    let R := fun i => shift (V i) (w i)
    let U := used981 V A w
    have eq (i) : (R i).card=(V i).card := shift_size _ _
    have sub (i) (a : i ∈ A) : R i ⊆ U := fun _ p => mem_biUnion.mpr ⟨i,a,p⟩
    have l := short1091 A R U (fun _ p => mem_biUnion.mp p) sub (fun _ p _ q => ok _ p _ q)
      (fun i a => by rw [eq];exact large i (mem_of_mem_erase a)) d (edge1086 _ _ _ _ line fail) k kd shape
      (fun i a => block1086 _ _ _ _ _ line (lock i a) (sub i a))
      (fun i a e => shiftRigid1041 _ _ _ (prev i (mem_of_mem_erase a) ((eq i).symm.trans e)))
    simp only [eq] at l
    have top := sum_le_sum_of_subset (f:=fun i => 2*(big953 (V i).card+pair953 (V i).card))
      (subset_univ (insert t A))
    rw [sum_insert (show t ∉ A from notMem_erase _ _),size,show big953 2=0 by rfl,
      show pair953 2=1 by rfl,← mul_sum (s:=univ),sum_add_distrib] at top
    have room : 2*((∑ i, big953 (V i).card) + ∑ i, pair953 (V i).card) < n := budget.2.1
    omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

open scoped Classical in
noncomputable def rank1093 (S : Finset (Fin n)) : ℕ :=
  if rigid975 S 4 then 0 else if rigid975 S 8 then 1 else if rigid975 S 6 then 2 else 3

def orbitWidth1093 (j : ℕ) := if j=1 then 4 else if j=2 then 3 else 5

lemma stride1093 (S : Finset (Fin n)) (x d : Fin n) (line : S={x,x+d})
    (k : ℕ) : rigid975 S k ↔ k • d=0 := by
  constructor
  · intro h
    simpa using h (x+d) (by simp [line]) x (by simp [line])
  intro h u mu v mv
  simp only [line,mem_insert,mem_singleton] at mu mv
  rw [smul_sub]
  rcases mu with rfl|rfl <;> rcases mv with rfl|rfl <;> simp [smul_add,h]

lemma wide1093 (S : Finset (Fin n)) (x d : Fin n) (line : S={x,x+d})
    (high : 0 < rank1093 S) : wide216 (d+d) (orbitWidth1093 (rank1093 S)) := by
  intro U ne cl
  have b := torsion974 U (d+d) cl
  have l := card_pos.mpr ne
  have no : 4 • d ≠ 0 := by
    intro e
    rw [rank1093,if_pos ((stride1093 S x d line 4).mpr e)] at high
    omega
  have two : 3 ≤ U.card := by
    by_contra! h
    rcases (by omega : U.card=1 ∨ U.card=2) with e|e
    · rw [e,one_smul] at b
      exact no (by rw [show 4 • d=(d+d)+(d+d) by abel,b,add_zero])
    rw [e,two_smul] at b
    exact no (by rwa [show 4 • d=(d+d)+(d+d) by abel])
  by_cases h : U.card=3
  · have nz : 6 • d=0 := by rw [show 6 • d=3 • (d+d) by abel,← h,b]
    have w : 8 • d ≠ 0 := by
      intro q
      exact no (by rw [show 4 • d=2 • (8 • d-6 • d) by abel,q,nz,sub_self,smul_zero])
    rw [rank1093,if_neg (mt (stride1093 S x d line 4).mp no),
      if_neg (mt (stride1093 S x d line 8).mp w),if_pos ((stride1093 S x d line 6).mpr nz),h]
    decide
  by_cases p : U.card=4
  · have nz : 8 • d=0 := by rw [show 8 • d=4 • (d+d) by abel,← p,b]
    rw [rank1093,if_neg (mt (stride1093 S x d line 4).mp no),
      if_pos ((stride1093 S x d line 8).mpr nz),p]
    decide
  unfold orbitWidth1093
  split_ifs <;> omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def waiting1094 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) :=
  univ.filter fun i => (V i).card=2 ∧ i ∉ A

def shortfall1094 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (d : Fin n) :=
  ∑ i ∈ A, deficit1087 (used981 V A w)ᶜ d (shift (V i) (w i))

lemma loss1094 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (large : ∀ i ∈ A, 2 ≤ (V i).card) (t : Fin n)
    (no : ¬∃ g, placed V (insert t A) g)
    (x d : Fin n) (line : V t={x,x+d}) (high : 0 < rank1093 (V t)) :
    let k := orbitWidth1093 (rank1093 (V t))
    2*n + 6*(waiting1094 V A).card + shortfall1094 V A w d ≤
      (∑ i, wt1087 k (V i).card)+2 := by
  let k := orbitWidth1093 (rank1093 (V t))
  let D := waiting1094 V A
  have two : wt1087 k 2=6 := by unfold k orbitWidth1093;split_ifs <;> rfl
  have dis : Disjoint A D := disjoint_left.mpr fun _ m p => (mem_filter.mp p).2.2 m
  have q := sum_le_sum_of_subset (f:=fun i => wt1087 k (V i).card) (subset_univ (A ∪ D))
  have p : (∑ i ∈ D, wt1087 k (V i).card)=6*D.card := by
    rw [sum_congr (show D=D from rfl) (f:=fun i => wt1087 k (V i).card) (g:=fun _ => 6)
      (by intro i m;rw [(mem_filter.mp m).2.1,two]),sum_const,smul_eq_mul,mul_comm]
  rw [sum_union dis,p] at q
  have l := obstruction1088 V A w ok large t no x d line k (wide1093 _ _ _ line high)
  change 2*n + 6*D.card + (∑ i ∈ A, deficit1087 (used981 V A w)ᶜ d (shift (V i) (w i))) ≤
    (∑ i, wt1087 k (V i).card)+2
  omega

lemma scale1094 (j : ℕ) :
    wt1087 3 j=wt944 j+middle953 j ∧ wt1087 4 j=wt944 j+extra953 j := by
  unfold wt1087 toll1087 wt944 middle953 extra953
  constructor <;> split_ifs <;> omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def stage1095 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n) :=
  (∀ i ∈ A, 2 ≤ (V i).card) ∧ (∀ i, 3 ≤ (V i).card → i ∈ A) ∧
  t ∉ A ∧ (V t).card=2 ∧ 0 < rank1093 (V t) ∧
  (∀ i ∈ A, (V i).card=2 → rank1093 (V i) ≤ rank1093 (V t))

def excess1095 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (d : Fin n) :=
  let k := orbitWidth1093 (rank1093 (V t))
  2*n + 6*(waiting1094 V A).card + shortfall1094 V A w d ≤ (∑ i, wt1087 k (V i).card)+2

def repair1095 (V : Fin n → Finset (Fin n)) :=
  ∀ (A : Finset (Fin n)) (t : Fin n) (w : Fin n → Fin n) (x d : Fin n),
    stage1095 V A t → placed V A w → V t={x,x+d} → d ≠ 0 →
    excess1095 V A t w d → ∃ g, placed V (insert t A) g

theorem layers1095 (V : Fin n → Finset (Fin n))
    (budget : budget953 (fun x => (V x).card))
    (base : ∃ w, placed V (univ.filter fun i => 3 ≤ (V i).card) w)
    (repair : repair1095 V) :
    ∃ g, placed V (univ.filter fun i => 2 ≤ (V i).card) g := by
  classical
  suffices ∀ L : Finset (Fin n), (∀ i ∈ L, 2 ≤ (V i).card) →
      (∀ i, 3 ≤ (V i).card → i ∈ L) → ∃ g, placed V L g from
    this _ (fun _ m => (mem_filter.mp m).2) (fun _ h => mem_filter.mpr ⟨mem_univ _,by omega⟩)
  intro L
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    intro large all
    let P := L.filter fun i => (V i).card=2 ∧ 0 < rank1093 (V i)
    by_cases h : P.Nonempty
    swap
    · refine first1092 V budget base L large ?_
      intro i m size
      by_contra no
      have pos : 0 < rank1093 (V i) := by
        unfold rank1093
        rw [if_neg no]
        split_ifs <;> decide
      exact h ⟨i,mem_filter.mpr ⟨m,size,pos⟩⟩
    obtain ⟨t,m,maximal⟩ := exists_max_image P (fun i => rank1093 (V i)) h
    obtain ⟨mt,size,pos⟩ := mem_filter.mp m
    let A := L.erase t
    have low (i) (p : i ∈ A) := large i (mem_of_mem_erase p)
    have keep (i) (g : 3 ≤ (V i).card) : i ∈ A :=
      mem_erase.mpr ⟨fun e => by rw [e,size] at g;omega,all i g⟩
    obtain ⟨w,ok⟩ := ih A (erase_ssubset mt) low keep
    have stage : stage1095 V A t := by
      refine ⟨low,keep,notMem_erase _ _,size,pos,?_⟩
      intro i p s
      by_cases r : 0 < rank1093 (V i)
      · exact maximal i (mem_filter.mpr ⟨mem_of_mem_erase p,s,r⟩)
      omega
    obtain ⟨x,d,line,nz⟩ := pair1092 _ size
    rw [← insert_erase mt]
    change ∃ g, placed V (insert t A) g
    by_contra no
    exact no (repair A t w x d stage ok line nz (loss1094 V A w ok low t no x d line pos))
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem third1096 (H : Finset (Fin n)) (d : Fin n) (size : Fintype.card (Fin n) < 3*H.card)
    (fail : ∀ x ∈ H, x+d ∉ H) : d+d+d ≠ 0 := by
  intro eq
  have t := triangle H d (-d)
  have f : (starts H d).card = 0 := by
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro x hx
    exact fail x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have ed : -d-d=d := by
    rw [sub_eq_iff_eq_add,eq_comm]
    exact eq_neg_of_add_eq_zero_left eq
  rw [ed,starts_neg,f] at t
  omega

lemma holes1096 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) :
    n + 6*(waiting1094 V A).card < 3*(used981 V A w)ᶜ.card := by
  let D := waiting1094 V A
  let f := fun i => big953 (V i).card + 2*pair953 (V i).card
  have a : ∑ i ∈ A, f i = (used981 V A w).card := by
    unfold used981
    rw [used_size V A w ok]
    refine sum_congr rfl fun i m => ?_
    have := stage.1 i m
    unfold f big953 pair953
    split_ifs <;> omega
  have b : ∑ i ∈ D, f i = D.card*2 := by
    rw [sum_congr (show D=D from rfl) (f:=f) (g:=fun _ => 2)
      (by intro i m;unfold f;rw [(mem_filter.mp m).2.1];rfl),sum_const,smul_eq_mul]
  have dis : Disjoint A D := disjoint_left.mpr fun _ m p => (mem_filter.mp p).2.2 m
  have l := sum_le_sum_of_subset (f:=f) (subset_univ (A ∪ D))
  rw [sum_union dis,a,b] at l
  have h : 3*(∑ i, f i) < 2*n := by
    unfold f
    rw [sum_add_distrib,← mul_sum]
    exact budget.1
  have r := card_add_card_compl (used981 V A w)
  rw [Fintype.card_fin] at r
  change n+6*D.card < _
  omega

lemma many1096 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (w : Fin n → Fin n)
    (d : Fin n) (ex : excess1095 V A t w d) (ordinary : rank1093 (V t)=3) :
    250*(6*(waiting1094 V A).card+shortfall1094 V A w d) <
      17*(∑ i, pair953 (V i).card)+500 := by
  have h : 250*(∑ i, wt944 (V i).card) < 500*n+17*(∑ i, pair953 (V i).card) := budget.2.2.1
  simp only [excess1095,ordinary,show orbitWidth1093 3=5 from rfl,ordinary1088] at ex
  omega

theorem light1096 (V : Fin n → Finset (Fin n))
    (cheap : (∑ i, wt1087 3 (V i).card) ≤ 2*n+3) : repair1095 V := by
  intro A t w x d stage _ _ _ ex
  have pos : 0 < (waiting1094 V A).card :=
    card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,stage.2.2.2.1,stage.2.2.1⟩⟩
  let k := orbitWidth1093 (rank1093 (V t))
  have hk : 3 ≤ k := by unfold k orbitWidth1093;split_ifs <;> decide
  have top : (∑ i, wt1087 k (V i).card) ≤ 2*n+3 := by
    refine le_trans (sum_le_sum ?_) cheap
    intro i _
    unfold wt1087 toll1087
    split_ifs <;> omega
  change 2*n + 6*(waiting1094 V A).card + shortfall1094 V A w d ≤ (∑ i, wt1087 k (V i).card)+2 at ex
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def late1097 (n : ℕ) [NeZero n] :=
  ∀ (V : Fin n → Finset (Fin n)), (∑ i, (V i).card)=n →
    budget953 (fun i => (V i).card) → 2*n+3 < (∑ i, wt1087 3 (V i).card) →
    ∀ (A : Finset (Fin n)) (t : Fin n) (w : Fin n → Fin n) (x d : Fin n),
    stage1095 V A t → placed V A w → V t={x,x+d} → d ≠ 0 →
    d+d+d ≠ 0 → excess1095 V A t w d → ∃ g, placed V (insert t A) g

theorem pack1097 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun i => (V i).card))
    (repair : repair1095 V) (size : (∑ i, (V i).card)=n) :
    ∃ w, placed V (univ.filter fun i => 2 ≤ (V i).card) w := by
  refine layers1095 V budget ?_ repair
  apply triples1083 V size budget
  exact all1014 V budget _ fun _ m => (mem_filter.mp m).2

theorem horiz1097 (late : late1097 n) : horizontal955 n := by
  intro V size budget
  refine pack1097 V budget ?_ size
  by_cases cheap : (∑ i, wt1087 3 (V i).card) ≤ 2*n+3
  · exact light1096 V cheap
  intro A t w x d stage ok line nz ex
  by_contra no
  have l := holes1096 V budget A t stage w ok
  have q := (stuck981 V A w ok t no).1
  have third := third1096 _ _ (by rw [Fintype.card_fin];exact lt_of_le_of_lt (Nat.le_add_right _ _) l)
    (edge1086 _ _ _ _ line q)
  exact no (late V size budget (by omega) A t w x d stage ok line nz third ex)

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def idle1101 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n) (d : Fin n) :=
  A.filter fun i => (V i).card=2 ∧ cost (shift (V i) (w i)) (used981 V A w)ᶜ d=0

lemma idleBound1101 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (d : Fin n) : 2*(idle1101 V A w d).card ≤ shortfall1094 V A w d := by
  let f := fun i => deficit1087 (used981 V A w)ᶜ d (shift (V i) (w i))
  refine le_trans ?_ (sum_le_sum_of_subset (f:=f) (show idle1101 V A w d ⊆ A from filter_subset _ _))
  have g (i) (m : i ∈ idle1101 V A w d) : f i=2 := by
    obtain ⟨_,s,c⟩ := mem_filter.mp m
    simp [f,deficit1087,shift_size,s,c]
  rw [sum_congr rfl g,sum_const,smul_eq_mul,mul_comm]

lemma size1101 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (d : Fin n) (ex : excess1095 V A t w d) (ordinary : rank1093 (V t)=3) :
    59 ≤ (∑ i, pair953 (V i).card) ∧ 184 ≤ n := by
  have pos : 0 < (waiting1094 V A).card :=
    card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,stage.2.2.2.1,stage.2.2.1⟩⟩
  have big := many1096 V budget A t w d ex ordinary
  simp only [excess1095,ordinary,show orbitWidth1093 3=5 from rfl,ordinary1088] at ex
  have cap (j : ℕ) : wt944 j ≤ 4*big953 j + 6*pair953 j := by
    unfold wt944 big953 pair953
    split_ifs <;> omega
  have hi := sum_le_sum (s:=univ) (fun i _ => cap (V i).card)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hi
  have top : 3*((∑ i, big953 (V i).card)+2*(∑ i, pair953 (V i).card)) < 2*n := budget.1
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma touch1102 (S U : Finset (Fin n)) (x d : Fin n) (pos : 0 < cost S Uᶜ d) :
    ∃ y ∈ S, ∃ h ∉ U, ∃ a, shift {x,x+d} (-a) = {y,h} := by
  unfold cost at pos
  rcases (show (hit S Uᶜ d).card ≠ 0 ∨ (hit S Uᶜ (-d)).card ≠ 0 by omega) with f|f
  · obtain ⟨y,m⟩ := card_pos.mp (Nat.pos_of_ne_zero f)
    obtain ⟨p,h⟩ := mem_filter.mp m
    refine ⟨y,p,y+d,mem_compl.mp h,y-x,?_⟩
    ext z
    rw [shift_mem,mem_insert,mem_singleton,mem_insert,mem_singleton,← sub_eq_add_neg,
      sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_sub_cancel,show x+d+(y-x)=y+d by abel]
  obtain ⟨y,m⟩ := card_pos.mp (Nat.pos_of_ne_zero f)
  obtain ⟨p,h⟩ := mem_filter.mp m
  refine ⟨y,p,y+ -d,mem_compl.mp h,y-d-x,?_⟩
  ext z
  rw [shift_mem,mem_insert,mem_singleton,mem_insert,mem_singleton,← sub_eq_add_neg,
    sub_eq_iff_eq_add,sub_eq_iff_eq_add,show x+(y-d-x)=y+ -d by abel,show x+d+(y-d-x)=y by abel,or_comm]

def replace1102 (A : Finset (Fin n)) (t i : Fin n) := insert t (A.erase i)

lemma exchange1102 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (miss : t ∉ A)
    (x d : Fin n) (line : V t={x,x+d}) (i : Fin n) (m : i ∈ A) (two : (V i).card=2)
    (touch : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d) :
    ∃ v, placed V (replace1102 A t i) v ∧ (∀ j ∈ A, v j=w j) ∧
      ∃ z, (used981 V (replace1102 A t i) v)ᶜ ⊆ insert z (used981 V A w)ᶜ := by
  obtain ⟨y,my,h,mh,a,e⟩ := touch1102 _ _ x d touch
  rw [← line] at e
  have old : placed V (A.erase i) w := fun _ p _ q => ok _ (mem_of_mem_erase p) _ (mem_of_mem_erase q)
  have free : ∀ s ∈ V t, s+a ∉ used981 V (A.erase i) w := by
    intro s ms p
    have r : s+a ∈ shift (V t) (-a) := (shift_mem _ _ _).mpr (by simpa using ms)
    obtain ⟨j,l,b⟩ := mem_biUnion.mp p
    rw [e,mem_insert,mem_singleton] at r
    obtain ⟨ne,g⟩ := mem_erase.mp l
    rcases r with r|r
    · exact disjoint_left.mp (ok j g i m ne) b (by rwa [r])
    exact mh (mem_biUnion.mpr ⟨j,g,by rwa [← r]⟩)
  let v := Function.update w t (-a)
  have same (j) (l : j ∈ A) : v j=w j := Function.update_of_ne (by rintro rfl;contradiction) _ _
  refine ⟨v,add981 V _ w old t a free,same,?_⟩
  have sz : ((shift (V i) (w i)).erase y).card=1 := by rw [card_erase_of_mem my,shift_size,two]
  obtain ⟨z,eq⟩ := card_eq_one.mp sz
  refine ⟨z,?_⟩
  intro u mu
  apply mem_insert.mpr
  by_cases out : u ∈ used981 V A w
  swap
  · exact .inr (mem_compl.mpr out)
  left
  obtain ⟨j,l,b⟩ := mem_biUnion.mp out
  by_cases ne : j=i
  swap
  · exact (mem_compl.mp mu (mem_biUnion.mpr ⟨j,mem_insert_of_mem
      (mem_erase.mpr ⟨ne,l⟩),by rwa [same j l]⟩)).elim
  subst j
  have uy : u ≠ y := by
    intro r
    apply mem_compl.mp mu
    have vt : v t= -a := Function.update_self _ _ _
    exact mem_biUnion.mpr ⟨t,mem_insert_self _ _,by rw [vt,e,r];simp⟩
  exact mem_singleton.mp (show u ∈ ({z} : Finset (Fin n)) by rw [← eq];exact mem_erase.mpr ⟨uy,b⟩)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma newHit1103 (H K S : Finset (Fin n)) (z d : Fin n) (sub : K ⊆ insert z H) :
    (hit S K d).card ≤ (hit S H d).card + (if z-d ∈ S then 1 else 0) := by
  by_cases e : z-d ∈ S
  · rw [if_pos e]
    apply le_trans _ (card_insert_le (z-d) (hit S H d))
    apply card_le_card
    intro x m
    obtain ⟨a,p⟩ := mem_filter.mp m
    rcases mem_insert.mp (sub p) with f|f
    · exact mem_insert.mpr (.inl (eq_sub_iff_add_eq.mpr f))
    exact mem_insert_of_mem (mem_filter.mpr ⟨a,f⟩)
  rw [if_neg e,add_zero]
  apply card_le_card
  intro x m
  obtain ⟨a,p⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨a,(mem_insert.mp (sub p)).resolve_left
    (fun f => e (by rwa [← eq_sub_iff_add_eq.mpr f]))⟩

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma replace1104 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t i : Fin n)
    (miss : t ∉ A) (two : (V t).card=2) (m : i ∈ A) (size : (V i).card=2) :
    insert i (replace1102 A t i)=insert t A ∧
    (waiting1094 V (replace1102 A t i)).card=(waiting1094 V A).card := by
  have ne : i ≠ t := fun e => miss (by rwa [← e])
  have p : t ∈ waiting1094 V A := mem_filter.mpr ⟨mem_univ _,two,miss⟩
  have r : i ∉ (waiting1094 V A).erase t := fun e => (mem_filter.mp (mem_of_mem_erase e)).2.2 m
  have eq : waiting1094 V (replace1102 A t i)=insert i ((waiting1094 V A).erase t) := by
    ext x
    simp only [waiting1094,replace1102,mem_filter,mem_univ,mem_erase,mem_insert]
    grind
  rw [eq,card_insert_of_notMem r,card_erase_add_one p]
  unfold replace1102
  rw [insert_comm,insert_erase m]
  exact ⟨rfl,rfl⟩

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma slide1105 (S U T : Finset (Fin n)) (x d : Fin n) (line : T={x,x+d})
    (sub : S ⊆ U) (lock : tight S (U \ S) T) (gap : line36 d S)
    (third : d+d+d ≠ 0) : cost S Uᶜ d ≤ 1 := by
  refine slide36 gap third (disjoint_left.mpr fun _ m p => mem_compl.mp p (sub m)) ?_
  intro t free y m h
  have clear (z) (l : z ∈ Uᶜ ∪ S) : z ∉ U \ S := by
    intro w
    exact (mem_union.mp l).elim (fun p => mem_compl.mp p (mem_sdiff.mp w).1) (mem_sdiff.mp w).2
  have away (v) (mv : v ∈ T) : y-x+v ∉ U \ S := by
    simp only [line,mem_insert,mem_singleton] at mv
    rcases mv with e|e
    · rw [e,sub_add_cancel]; exact clear _ m
    rw [e,show y-x+(x+d)=y+d by abel]; exact clear _ h
  obtain ⟨v,mv,z,mz,e⟩ := lock t (fun _ q => clear _ (free _ q)) (y-x) away
  simp only [line,mem_insert,mem_singleton] at mv
  rcases mv with r|r
  · left
    rw [r,sub_add_cancel] at e
    simpa [e] using mz
  rw [r,show y-x+(x+d)=y+d by abel] at e
  right
  rwa [shift_mem,e,add_neg_cancel_right]

lemma copy1105 (S : Finset (Fin n)) (d : Fin n) (gap : line36 d S)
    (z : Fin n) : line36 d (shift S z) := by
  obtain ⟨x,eq⟩ := gap
  refine ⟨x-z,?_⟩
  ext u
  rw [shift_mem,eq,mem_insert,mem_singleton,mem_insert,mem_singleton,← eq_sub_iff_add_eq,
      ← eq_sub_iff_add_eq,show x+d-z=x-z+d by abel]

open scoped Classical in
noncomputable def copies1105 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (d : Fin n) :=
  A.filter fun j => line36 d (V j)

theorem bound1105 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (large : ∀ i ∈ A, 2 ≤ (V i).card)
    (x d : Fin n) (line : V t={x,x+d}) (third : d+d+d ≠ 0)
    (no : ¬∃ g, placed V (insert t A) g) :
    (copies1105 V A d).card ≤ shortfall1094 V A w d := by
  classical
  let D := copies1105 V A d
  let U := used981 V A w
  have lock := (stuck981 V A w ok t no).2
  have point (j) (m : j ∈ D) :
      1 ≤ deficit1087 Uᶜ d (shift (V j) (w j)) := by
    obtain ⟨a,b⟩ := mem_filter.mp m
    have sub : shift (V j) (w j) ⊆ U := fun _ p => mem_biUnion.mpr ⟨j,a,p⟩
    have z := slide1105 _ U _ x d line sub (lock j a) (copy1105 _ d b (w j)) third
    obtain ⟨u,eq⟩ := b
    have s := card_insert_le u ({u+d} : Finset (Fin n))
    rw [card_singleton,← eq] at s
    have := large j a
    unfold deficit1087
    rw [if_pos (show (shift (V j) (w j)).card=2 by rw [shift_size];omega)]
    omega
  have h := sum_le_sum point
  rw [sum_const,smul_eq_mul,mul_one] at h
  exact h.trans (sum_le_sum_of_subset (show D ⊆ A from filter_subset _ _))
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def rest1113 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (i : Fin n) (w : Fin n → Fin n) (e : Fin n) :=
  ∑ j ∈ A.erase i, deficit1087 (used981 V A w)ᶜ e (shift (V j) (w j))

lemma transfer1113 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t i : Fin n)
    (w v : Fin n → Fin n) (ok : placed V A w) (same : ∀ j ∈ A, v j=w j)
    (z d : Fin n) (sub : (used981 V (replace1102 A t i) v)ᶜ ⊆ insert z (used981 V A w)ᶜ) :
    rest1113 V A i w d ≤ shortfall1094 V (replace1102 A t i) v d + 2 := by
  let R := fun j => shift (V j) (w j)
  let H := (used981 V A w)ᶜ
  let K := (used981 V (replace1102 A t i) v)ᶜ
  let E := A.erase i
  have total (y : Fin n) : (∑ j ∈ E, if y ∈ R j then 1 else 0 : ℕ) ≤ 1 := by
    rw [← card_filter]
    refine card_le_one.mpr fun j p k q => ?_
    obtain ⟨a,b⟩ := mem_filter.mp p
    obtain ⟨e,f⟩ := mem_filter.mp q
    by_contra ne
    exact disjoint_left.mp (ok j (mem_of_mem_erase a) k (mem_of_mem_erase e) ne) b f
  have point (j) (p : j ∈ E) : deficit1087 H d (R j) ≤ deficit1087 K d (shift (V j) (v j))
      + (if z-d ∈ R j then 1 else 0) + (if z- -d ∈ R j then 1 else 0) := by
    have a := newHit1103 H K (R j) z d sub
    have b := newHit1103 H K (R j) z (-d) sub
    rw [same j (mem_of_mem_erase p)]
    change deficit1087 H d (R j) ≤ deficit1087 K d (R j) + _ + _
    unfold deficit1087 cost
    split <;> omega
  have c := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib] at c
  have l := sum_le_sum_of_subset (f:=fun j => deficit1087 K d (shift (V j) (v j)))
    (show E ⊆ replace1102 A t i from subset_insert _ _)
  have h₁ := total (z-d)
  have h₂ := total (z- -d)
  change (∑ j ∈ A.erase i, deficit1087 H d (R j)) ≤ (∑ j ∈ replace1102 A t i, deficit1087 K d (shift (V j) (v j))) + 2
  unfold E at c l h₁ h₂
  omega

theorem active1113 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (no : ¬∃ g, placed V (insert t A) g)
    (i : Fin n) (m : i ∈ A) (two : (V i).card=2)
    (touch : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d)
    (y e : Fin n) (gap : V i={y,y+e}) :
    e+e+e ≠ 0 ∧ (0 < rank1093 (V i) →
      2*n+6*(waiting1094 V A).card + rest1113 V A i w e ≤
        (∑ j, wt1087 (orbitWidth1093 (rank1093 (V i))) (V j).card)+4) := by
  let B := replace1102 A t i
  have miss := stage.2.2.1
  have sz := stage.2.2.2.1
  obtain ⟨v,p,same,z,sub⟩ := exchange1102 V A t w ok miss x d line i m two touch
  obtain ⟨eq,r⟩ := replace1104 V A t i miss sz m two
  have fail : ¬∃ g, placed V (insert i B) g := by unfold B;rwa [eq]
  have low (j) (h : j ∈ B) : 2 ≤ (V j).card := by
    rcases mem_insert.mp h with l|l
    · rw [l,sz]
    exact stage.1 j (mem_of_mem_erase l)
  constructor
  · have l := holes1096 V budget A t stage w ok
    have b : (used981 V A w).card = (used981 V B v).card := by
      unfold used981
      rw [used_size V A w ok,used_size V B v p]
      unfold B replace1102
      rw [sum_insert (fun h => miss (mem_of_mem_erase h)),← add_sum_erase A _ m,sz,two]
    rw [card_compl,b,← card_compl] at l
    exact third1096 _ _ (by rw [Fintype.card_fin];exact lt_of_le_of_lt (Nat.le_add_right _ _) l)
      (edge1086 _ _ _ _ gap (stuck981 V B v p i fail).1)
  intro high
  have l := loss1094 V B v p low i fail y e gap high
  unfold B at l
  rw [r] at l
  have h := transfer1113 V A t i w v ok same z e sub
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem frequency1106 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (no : ¬∃ g, placed V (insert t A) g)
    (i : Fin n) (m : i ∈ A) (two : (V i).card=2)
    (touch : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d)
    (y e : Fin n) (gap : V i={y,y+e}) :
    (0 < rank1093 (V i) →
      2*n+6*(waiting1094 V A).card + (copies1105 V A e).card ≤
        (∑ j, wt1087 (orbitWidth1093 (rank1093 (V i))) (V j).card)+3) := by
  classical
  let B := replace1102 A t i
  have miss := stage.2.2.1
  have sz := stage.2.2.2.1
  obtain ⟨v,p,_⟩ := exchange1102 V A t w ok miss x d line i m two touch
  obtain ⟨eq,r⟩ := replace1104 V A t i miss sz m two
  have fail : ¬∃ g, placed V (insert i B) g := by unfold B;rwa [eq]
  have low (j) (h : j ∈ B) : 2 ≤ (V j).card := by
    rcases mem_insert.mp h with l|l
    · rw [l,sz]
    exact stage.1 j (mem_of_mem_erase l)
  intro high
  have third := (active1113 V budget A t stage w ok x d line no i m two touch y e gap).1
  have l := loss1094 V B v p low i fail y e gap high
  have f := bound1105 V B i v p low y e gap third fail
  have le : copies1105 V A e ⊆ insert i (copies1105 V B e) := by
    intro j h
    obtain ⟨a,b⟩ := mem_filter.mp h
    by_cases q : j=i
    · exact mem_insert.mpr (.inl q)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨q,a⟩),b⟩)
  have := (card_le_card le).trans (card_insert_le _ _)
  change (waiting1094 V B).card=(waiting1094 V A).card at r
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def scarce1108 (H : Finset (Fin n)) (e : Fin n) := (starts H e).card ≤ 2

lemma rare1108 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (miss : t ∉ A) (st : (V t).card=2)
    (x d : Fin n) (line : V t={x,x+d})
    (no : ¬∃ g, placed V (insert t A) g)
    (i : Fin n) (m : i ∈ A) (two : (V i).card=2)
    (touch : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d)
    (y e : Fin n) (gap : V i={y,y+e}) : scarce1108 (used981 V A w)ᶜ e := by
  let U := used981 V A w
  let B := replace1102 A t i
  obtain ⟨v,p,_,z,sub⟩ := exchange1102 V A t w ok miss x d line i m two touch
  let W := used981 V B v
  have fail : ¬∃ g, placed V (insert i B) g := by
    unfold B replace1102
    rwa [insert_comm,insert_erase m]
  have eq : U.card=W.card := by
    unfold U W used981
    rw [used_size V A w ok,used_size V B v p]
    unfold B replace1102
    rw [sum_insert (fun h => miss (mem_of_mem_erase h)),← add_sum_erase A _ m,st,two]
  have low : (Wᶜ \ Uᶜ).card ≤ 1 := by
    apply le_trans (card_le_card (show Wᶜ \ Uᶜ ⊆ {z} from fun _ a =>
      mem_singleton.mpr ((mem_insert.mp (sub (mem_sdiff.mp a).1)).resolve_right (mem_sdiff.mp a).2))) (card_singleton _).le
  have l : (Uᶜ \ Wᶜ).card ≤ 1 := by
    rw [card_sdiff_comm (show Uᶜ.card=Wᶜ.card by rw [card_compl,card_compl,eq])]
    exact low
  obtain ⟨h,bound⟩ := card_le_one_iff_subset_singleton.mp l
  have keep (u) (m' : u ∈ Uᶜ) (ne : u ≠ h) : u ∈ Wᶜ := by
    by_contra g
    exact ne (mem_singleton.mp (bound (mem_sdiff.mpr ⟨m',g⟩)))
  by_contra q
  obtain ⟨u,b,c,f,g⟩ := relocate (lt_of_not_ge q) h
  exact edge1086 _ _ _ _ gap (stuck981 V B v p i fail).1 u (keep u b f) (keep _ c g)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma neg1109 {H : Finset (Fin n)} {a : Fin n} (m : scarce1108 H a) :
    scarce1108 H (-a) := by
  unfold scarce1108
  rwa [starts_neg]

theorem sumfree1109 {H : Finset (Fin n)} (many : n+6 < 3*H.card)
    {a b : Fin n} (m : scarce1108 H a) (l : scarce1108 H b) :
    ¬scarce1108 H (a+b) := by
  intro p
  have q := triangle H (-a) b
  rw [Fintype.card_fin,starts_neg,sub_neg_eq_add,add_comm b a] at q
  unfold scarce1108 at *
  omega

lemma spread1109 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (no : ¬∃ g, placed V (insert t A) g) :
    let H := (used981 V A w)ᶜ
    n+6 < 3*H.card ∧ scarce1108 H d ∧ ∀ i ∈ A, (V i).card=2 →
      0 < cost (shift (V i) (w i)) H d → ∀ e, line36 e (V i) → scarce1108 H e := by
  have pos : 0 < (waiting1094 V A).card :=
    card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,stage.2.2.2.1,stage.2.2.1⟩⟩
  have h := holes1096 V budget A t stage w ok
  have f := edge1086 _ _ _ _ line (stuck981 V A w ok t no).1
  refine ⟨(lt_of_le_of_lt (by omega) h),?_,?_⟩
  · have eq : starts (used981 V A w)ᶜ d=∅ := eq_empty_iff_forall_notMem.mpr
      fun _ p => f _ (mem_filter.mp p).1 (mem_filter.mp p).2
    unfold scarce1108
    rw [eq,card_empty]
    decide
  rintro i m two touch e ⟨y,gap⟩
  exact rare1108 V A t w ok stage.2.2.1 stage.2.2.2.1 x d line no i m two touch y e gap
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I]

def edgeAt (d x : G) : Finset G := {x,x+d}

lemma edge_sz {d : G} (ne : d ≠ 0) (x : G) : (edgeAt d x).card = 2 := by
  simp [edgeAt, ne]

def MatchingOn (A : Finset I) (d : I → G) (X : Finset G) (P : I → Finset G) : Prop :=
  (∀ i ∈ A, (∃ x, P i = edgeAt (d i) x) ∧ P i ⊆ X) ∧
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (P i) (P j)

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def exits838 (S H : Finset G) (d : G) : Finset G :=
  H.filter fun z => z-d ∈ S ∨ z+d ∈ S

theorem single838 {S H : Finset G} {d z : G} (full : 2 ≤ cost S H d)
    (only : exits838 S H d ⊆ {z}) : z-d ∈ S ∧ z+d ∈ S := by
  have aux (e : G) (he : e=d ∨ e= -d) : hit S H e ⊆ {z-e} := by
    intro w hw
    obtain ⟨hs,hh⟩ := mem_filter.mp hw
    have mem : w+e ∈ exits838 S H d := by
      refine mem_filter.mpr ⟨hh,?_⟩
      rcases he with rfl|rfl
      · exact Or.inl (by simpa)
      · exact Or.inr (by simpa)
    rw [←mem_singleton.mp (only mem)]
    simp
  have a := aux d (.inl rfl)
  have b := aux (-d) (.inr rfl)
  have ha := card_le_card a
  have hb := card_le_card b
  rw [card_singleton] at ha hb
  unfold cost at full
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (hit S H d).card by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (hit S H (-d)).card by omega)
  have au := mem_singleton.mp (a hu)
  have bv := mem_singleton.mp (b hv)
  rw [sub_neg_eq_add] at bv
  exact ⟨au ▸ (mem_filter.mp hu).1,bv ▸ (mem_filter.mp hv).1⟩

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem collide881 {S H : Finset G} {d e : G}
    (line : ∃ y, S = edgeAt e y) (nonzero : d+d ≠ 0)
    (full : 2 ≤ cost S H d)
    (outside : ¬ (e=d+d ∨ e= -(d+d))) :
    2 ≤ (exits838 S H d).card := by
  by_contra h
  obtain ⟨z,hs⟩ : (exits838 S H d).Nonempty := by
    by_contra hn
    unfold cost at full
    have clear (u : G) (hu : u=d ∨ u= -d) : hit S H u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨p,q⟩ := mem_filter.mp hy
      apply hn
      refine ⟨y+u, mem_filter.mpr ⟨q,?_⟩⟩
      rcases hu with rfl|rfl
      · exact Or.inl (by simpa)
      · exact Or.inr (by simpa)
    rw [clear d (.inl rfl),clear _ (.inr rfl)] at full
    simp at full
  have only : exits838 S H d ⊆ {z} := by
    intro w hw
    exact mem_singleton.mpr (card_le_one.mp (show (exits838 S H d).card ≤ 1 by omega) w hw z hs)
  obtain ⟨a,b⟩ := single838 full only
  obtain ⟨y,rfl⟩ := line
  simp only [edgeAt,mem_insert,mem_singleton] at a b
  have ne : z-d ≠ z+d := by
    intro eq
    rw [sub_eq_add_neg] at eq
    exact nonzero (neg_eq_iff_add_eq_zero.mp (add_left_cancel eq))
  have gap : e=d+d ∨ e= -(d+d) := by
    rcases a with a|a <;> rcases b with b|b
    · exact (ne (a.trans b.symm)).elim
    · left
      rw [←a] at b
      exact add_left_cancel (a:=z-d) (by rw [← b]; abel)
    · right
      rw [←b] at a
      exact add_left_cancel (a:=z+d) (by rw [← a]; abel)
    · exact (ne (a.trans b.symm)).elim
  exact outside gap
end Gap

open Finset
namespace Gap
variable {I : Type*} [DecidableEq I]

theorem popular874 (A : Finset I) (left right : I → Finset I) (t L : ℕ)
    (few : ∀ i ∈ A, 2 * (A.filter fun j => i ∉ left j ∧ i ∉ right j).card ≤ L+4) :
    2*((A.filter fun j => (left j).card ≤ t ∧ (right j).card ≤ t).card * (A.card - 2*t)) ≤ A.card*(L+4) := by
  let B := A.filter fun j => (left j).card ≤ t ∧ (right j).card ≤ t
  let f (i j : I) := if i ∉ left j ∧ i ∉ right j then (1:ℕ) else 0
  have row (i : I) (hi : i ∈ A) : 2*(∑ j ∈ B, f i j) ≤ L+4 := by
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    exact le_trans (Nat.mul_le_mul_left 2 (card_le_card
      (filter_subset_filter _ (filter_subset _ _)))) (few i hi)
  have col (j : I) (hj : j ∈ B) : A.card - 2*t ≤ ∑ i ∈ A,f i j := by
    obtain ⟨_,x,y⟩ := mem_filter.mp hj
    have sub : A ⊆ (A.filter fun i => i ∉ left j ∧ i ∉ right j) ∪ (left j ∪ right j) := by
      intro i hi
      by_cases h : i ∈ left j ∪ right j
      · exact mem_union_right _ h
      · simp only [mem_union,not_or] at h
        exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    have h := (card_le_card sub).trans (card_union_le _ _)
    have h' := card_union_le (left j) (right j)
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    omega
  have x := sum_le_sum col
  have y := sum_le_sum row
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at x y
  rw [sum_comm] at x
  exact (Nat.mul_le_mul_left 2 x).trans y
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def reaches1114 (D : Finset (Fin n)) (H : Finset (Fin n)) (e : Fin n → Fin n) (x : Fin n) :=
  D.filter fun i => x+e i ∈ H ∨ x-e i ∈ H

structure network1114 (D : Finset (Fin n)) (R : Fin n → Finset (Fin n)) (H : Finset (Fin n))
    (e : Fin n → Fin n) (L : ℕ) : Prop where
  dis : Set.PairwiseDisjoint (D : Set (Fin n)) R
  clear : ∀ i ∈ D, Disjoint (R i) H
  line : ∀ i ∈ D, line36 (e i) (R i)
  size : ∀ i ∈ D, (R i).card=2
  nz : ∀ i ∈ D, e i+e i ≠ 0
  many : n+6 < 3*H.card
  scarce : ∀ i ∈ D, scarce1108 H (e i)
  copies : ∀ a, (D.filter fun i => e i=a ∨ e i= -a).card ≤ L+1
  loss : ∀ i ∈ D, (∑ j ∈ D.erase i, deficit1087 H (e i) (R j)) ≤ L+2

lemma reverse1114 (S : Finset (Fin n)) (a : Fin n) (h : line36 (-a) S) : line36 a S := by
  obtain ⟨x,g⟩ := h
  exact ⟨x+ -a,by rw [g,neg_add_cancel_right,pair_comm]⟩

theorem networkOf1114 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (no : ¬∃ g, placed V (insert t A) g)
    (D : Finset (Fin n)) (sub : D ⊆ A)
    (two : ∀ i ∈ D, (V i).card=2) (ord : ∀ i ∈ D, rank1093 (V i)=3)
    (touch : ∀ i ∈ D, 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d)
    (e : Fin n → Fin n) (gaps : ∀ i ∈ D, line36 (e i) (V i))
    (L : ℕ) (price : L+6*(waiting1094 V A).card+2*n=(∑ j, wt944 (V j).card)+2) :
    network1114 D (fun i => shift (V i) (w i)) (used981 V A w)ᶜ e L := by
  classical
  obtain ⟨many,_,rare⟩ := spread1109 V budget A t stage w ok x d line no
  refine ⟨fun _ a _ b => ok _ (sub a) _ (sub b),?_,fun i m => copy1105 _ _ (gaps i m) _,
    fun i m => (shift_size _ _).trans (two i m),?_,many,
    fun i m => rare i (sub m) (two i m) (touch i m) _ (gaps i m),?_,?_⟩
  · intro i m
    exact disjoint_left.mpr fun _ p q => mem_compl.mp q (mem_biUnion.mpr ⟨i,sub m,p⟩)
  · intro i m h
    obtain ⟨y,g⟩ := gaps i m
    have r := (stride1093 _ _ _ g 4).mpr (by rw [show 4 • e i=(e i+e i)+(e i+e i) by abel,h,zero_add])
    have l := ord i m
    rw [rank1093,if_pos r] at l
    omega
  · intro a
    let B := D.filter fun i => e i=a ∨ e i= -a
    have c : B ⊆ copies1105 V A a := by
      intro i m
      obtain ⟨p,h⟩ := mem_filter.mp m
      have g := gaps i p
      refine mem_filter.mpr ⟨sub p,?_⟩
      rcases h with l|l
      · rwa [l] at g
      apply reverse1114
      rwa [l] at g
    rcases B.eq_empty_or_nonempty with h|⟨i,m⟩
    · change B.card ≤ _
      simp [h]
    have p := (mem_filter.mp m).1
    obtain ⟨y,g⟩ := (mem_filter.mp (c m)).2
    have l := frequency1106 V budget A t stage w ok x d line no i (sub p) (two i p) (touch i p) y a g
      (by rw [ord i p];decide)
    simp only [ord i p,show orbitWidth1093 3=5 from rfl,ordinary1088] at l
    exact (card_le_card c).trans (by omega)
  intro i m
  obtain ⟨y,g⟩ := gaps i m
  have l := (active1113 V budget A t stage w ok x d line no i (sub m) (two i m) (touch i m)
    y _ g).2 (by rw [ord i m];decide)
  simp only [ord i m,show orbitWidth1093 3=5 from rfl,ordinary1088] at l
  exact le_trans (sum_le_sum_of_subset (erase_subset_erase i sub))
    (show rest1113 V A i w (e i) ≤ L+2 by omega)
end Gap

open Finset
namespace Gap
variable {I G : Type*} [DecidableEq I] [DecidableEq G]

theorem helper1115 (K bad used : Finset I) (F : Finset G)
    (toHub fromHub : I → Finset G) (L : ℕ)
    (rich : L+5+F.card*(L+3) < K.card) (busy : used.card ≤ 3)
    (bound : bad.card ≤ L+2)
    (incoming : ∀ i ∈ K, (toHub i).Nonempty)
    (outgoing : ∀ i ∈ K, i ∉ bad → i ∉ used → 2 ≤ (fromHub i).card)
    (few : ∀ z ∈ F, (K.filter fun i => z ∈ toHub i).card ≤ L+1)
    (distinct : ∀ z ∈ F, (K.filter fun i => z ∈ fromHub i).card ≤ 2) :
    ∃ i ∈ K, i ∉ used ∧ ∃ x ∈ toHub i, x ∉ F ∧ ∃ y ∈ fromHub i, y ∉ F ∧ x ≠ y := by
  let U := F.biUnion fun z => K.filter fun i => z ∈ toHub i
  let V := F.biUnion fun z => K.filter fun i => z ∈ fromHub i
  have u : U.card ≤ F.card*(L+1) := by
    refine card_biUnion_le.trans ((sum_le_sum few).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact le_rfl
  have v : V.card ≤ F.card*2 := by
    refine card_biUnion_le.trans ((sum_le_sum distinct).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact le_rfl
  have notsub : ¬ K ⊆ used ∪ bad ∪ U ∪ V := by
    intro h
    have := (card_le_card h).trans (card_union_le _ _)
    have h1 := card_union_le (used ∪ bad) U
    have h2 := card_union_le used bad
    rw [Nat.mul_add] at rich
    rw [Nat.mul_add] at u
    omega
  obtain ⟨i,hi,ho⟩ := not_subset.mp notsub
  simp only [mem_union,not_or] at ho
  obtain ⟨⟨⟨nu,nb⟩,hu⟩,hv⟩ := ho
  obtain ⟨x,hx⟩ := incoming i hi
  refine ⟨i,hi,nu,x,hx,fun h => hu (mem_biUnion.mpr ⟨x,h,mem_filter.mpr ⟨hi,hx⟩⟩),?_⟩
  have free (y : G) (hy : y ∈ fromHub i) : y ∉ F := fun h =>
    hv (mem_biUnion.mpr ⟨y,h,mem_filter.mpr ⟨hi,hy⟩⟩)
  have h := outgoing i hi nb nu
  · have hh : ¬ fromHub i ⊆ {x} := by
      intro he
      have := card_le_card he
      rw [card_singleton] at this
      omega
    obtain ⟨y,hy,ne⟩ := not_subset.mp hh
    exact ⟨y,hy,free y hy,Ne.symm (by simpa using ne)⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {D : Finset (Fin n)} {R : Fin n → Finset (Fin n)}
  {H : Finset (Fin n)} {e : Fin n → Fin n} {L : ℕ}

lemma exit1116 {S : Finset (Fin n)} {d z : Fin n} (m : z ∈ exits838 S H d) :
    ∃ y ∈ S, line36 d {y,z} := by
  rcases (mem_filter.mp m).2 with h|h
  · exact ⟨_,h,z-d,by rw [sub_add_cancel]⟩
  exact ⟨_,h,z,pair_comm _ _⟩

theorem pick1116 (net : network1114 D R H e L) (i : Fin n) (m : i ∈ D) (x : Fin n)
    (used F : Finset (Fin n)) (busy : used.card ≤ 3) (mi : i ∈ used)
    (pop : L+5+F.card*(L+3) < (reaches1114 D H e x).card) :
    ∃ j ∈ D, j ∉ used ∧ ∃ a ∈ R j, ∃ u ∈ H \ F, ∃ v ∈ H \ F,
      u ≠ v ∧ line36 (e j) {x,u} ∧ line36 (e i) {a,v} := by
  let K := reaches1114 D H e x
  let B := (D.erase i).filter fun j => cost (R j) H (e i) < 2
  have kd : K ⊆ D := filter_subset _ _
  have bad : B.card ≤ L+2 := by
    have low (j) (h : j ∈ B) : 1 ≤ deficit1087 H (e i) (R j) := by
      obtain ⟨a,b⟩ := mem_filter.mp h
      rw [deficit1087,if_pos (net.size j (mem_of_mem_erase a))]
      omega
    have g := sum_le_sum low
    rw [sum_const,smul_eq_mul,mul_one] at g
    exact g.trans ((sum_le_sum_of_subset (show B ⊆ D.erase i from filter_subset _ _)).trans (net.loss i m))
  let T := fun j => exits838 {x} H (e j)
  let W := fun j => exits838 (R j) H (e i)
  have incoming (j) (h : j ∈ K) : (T j).Nonempty := by
    rcases (mem_filter.mp h).2 with a|a
    · exact ⟨_,mem_filter.mpr ⟨a,.inl (by simp)⟩⟩
    exact ⟨_,mem_filter.mpr ⟨a,.inr (by simp)⟩⟩
  have out (j) (h : j ∈ K) (q : j ∉ insert i B) : 2 ≤ (W j).card := by
    have l := kd h
    apply collide881 (e:=e j) (net.line j l) (net.nz i m)
    · by_contra! p
      simp only [mem_insert,not_or] at q
      exact q.2 (mem_filter.mpr ⟨mem_erase.mpr ⟨q.1,l⟩,p⟩)
    have z := sumfree1109 net.many (net.scarce i m) (net.scarce i m)
    have f := net.scarce j l
    rintro (a|a)
    · exact z (by rwa [a] at f)
    apply z
    rw [a] at f
    simpa using neg1109 f
  have few (z) (_ : z ∈ F) : (K.filter fun j => z ∈ T j).card ≤ L+1 := by
    refine le_trans (card_le_card ?_) (net.copies (z-x))
    intro j h
    obtain ⟨a,b⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨kd a,?_⟩
    rcases (mem_filter.mp b).2 with p|p <;> rw [mem_singleton] at p
    · left;rw [← p];abel
    right;rw [← p];abel
  have distinct (z) (_ : z ∈ F) : (K.filter fun j => z ∈ W j).card ≤ 2 := by
    let C := fun y => K.filter fun j => y ∈ R j
    have one (y) : (C y).card ≤ 1 := by
      refine card_le_one.mpr fun j h k g => ?_
      obtain ⟨a,b⟩ := mem_filter.mp h
      obtain ⟨p,q⟩ := mem_filter.mp g
      by_contra ne
      exact disjoint_left.mp (net.dis (kd a) (kd p) ne) b q
    refine le_trans (card_le_card ?_) ((card_union_le (C (z-e i)) (C (z+e i))).trans
      (Nat.add_le_add (one _) (one _)))
    intro j h
    obtain ⟨a,b⟩ := mem_filter.mp h
    rcases (mem_filter.mp b).2 with p|p
    · exact mem_union_left _ (mem_filter.mpr ⟨a,p⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨a,p⟩)
  have out' (j) (h : j ∈ K) (q : j ∉ B) (neq : j ≠ i) : 2 ≤ (W j).card :=
    out j h (by simp [q,neq])
  obtain ⟨j,h,g,u,a,b,v,c,l,ne⟩ := helper1115 K B used F T W L pop busy bad incoming
    (fun j h q neq => out' j h q (fun r => neq (r ▸ mi))) few distinct
  obtain ⟨y,p,hj⟩ := exit1116 a
  obtain ⟨r,w,hi⟩ := exit1116 c
  rw [mem_singleton] at p
  subst y
  exact ⟨j,kd h,g,r,w,u,mem_sdiff.mpr ⟨(mem_filter.mp a).1,b⟩,v,
    mem_sdiff.mpr ⟨(mem_filter.mp c).1,l⟩,ne,hj,hi⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma translate1117 (V S : Finset (Fin n)) (d : Fin n) (l : line36 d V) (r : line36 d S) :
    ∃ a, shift V a = S := by
  obtain ⟨x,h⟩ := l
  obtain ⟨y,g⟩ := r
  refine ⟨x-y,?_⟩
  ext u
  rw [shift_mem,h,g,mem_insert,mem_singleton,mem_insert,mem_singleton,
    ← eq_sub_iff_add_eq,← eq_sub_iff_add_eq,show x-(x-y)=y by abel,
    show x+d-(x-y)=y+d by abel]

lemma place1117 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (i : Fin n) (S : Finset (Fin n))
    (fit : ∃ a, shift (V i) a = S) (clear : ∀ z ∈ S, z ∉ used981 V A w) :
    ∃ g, placed V (insert i A) g ∧ (∀ j, j ≠ i → g j=w j) ∧
      used981 V (insert i A) g ⊆ S ∪ used981 V A w := by
  obtain ⟨a,h⟩ := fit
  let g := Function.update w i (-(-a))
  have same (j) (ne : j ≠ i) : g j=w j := Function.update_of_ne ne _ _
  refine ⟨g,add981 V A w ok i (-a) ?_,same,?_⟩
  · intro y m
    apply clear
    rw [← h,shift_mem,neg_add_cancel_right]
    exact m
  intro z mz
  obtain ⟨j,m,p⟩ := mem_biUnion.mp mz
  by_cases ne : j=i
  · subst j
    exact mem_union_left _ (by simpa [g,h] using p)
  rw [same j ne] at p
  exact mem_union_right _ (mem_biUnion.mpr ⟨j,(mem_insert.mp m).resolve_left ne,p⟩)

lemma drop1117 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (j : Fin n) (m : j ∈ A) :
    placed V (A.erase j) w ∧ used981 V (A.erase j) w ⊆ used981 V A w \ shift (V j) (w j) := by
  refine ⟨fun _ p _ q => ok _ (mem_of_mem_erase p) _ (mem_of_mem_erase q),?_⟩
  intro x h
  obtain ⟨i,p,b⟩ := mem_biUnion.mp h
  obtain ⟨ne,g⟩ := mem_erase.mp p
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,g,b⟩,disjoint_left.mp (ok i g j m ne) b⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {D : Finset (Fin n)} {R : Fin n → Finset (Fin n)}
  {H : Finset (Fin n)} {e : Fin n → Fin n} {L : ℕ}

theorem restore1118 (net : network1114 D R H e L) (V : Fin n → Finset (Fin n))
    (gaps : ∀ i ∈ D, line36 (e i) (V i)) (hub : Fin n → Fin n) (q : ℕ) (C : Finset (Fin n))
    (sub : C ⊆ D) (loc : ∀ i ∈ C, hub i ∈ R i)
    (pop : ∀ i ∈ C, L+5+q*(L+3) < (reaches1114 D H e (hub i)).card)
    (A : Finset (Fin n)) (w : Fin n → Fin n) (ok : placed V A w)
    (free : ∀ i ∈ C, hub i ∉ used981 V A w)
    (J F : Finset (Fin n)) (blocked : C ⊆ J)
    (busy : J.card+C.card ≤ 4) (spent : F.card+2*C.card ≤ q+2)
    (same : ∀ i ∈ D, i ∉ J → i ∈ A ∧ shift (V i) (w i)=R i)
    (holes : ∀ z ∈ H \ F, z ∉ used981 V A w) :
    ∃ g, placed V (C ∪ A) g := by
  induction C using Finset.strongInductionOn generalizing A w J F with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with h|⟨i,m⟩
    · rw [h,empty_union]; exact ⟨w,ok⟩
    have pos := card_pos.mpr (show C.Nonempty from ⟨i,m⟩)
    have count : F.card ≤ q := by omega
    obtain ⟨j,mj,nj,a,ma,u,mu,v,mv,ne,gj,gi⟩ :=
      pick1116 net i (sub m) (hub i) J F (by omega) (blocked m)
        ((Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _).trans_lt (pop i m))
    have ji : j ≠ i := fun l => nj (l.symm ▸ blocked m)
    have hi := loc i m
    have hu := (mem_sdiff.mp mu).1
    have hv := (mem_sdiff.mp mv).1
    obtain ⟨p,eq⟩ := same j mj nj
    obtain ⟨old,cut⟩ := drop1117 V A w ok j p
    rw [eq] at cut
    have away (x) (l : x ∉ used981 V A w) : x ∉ used981 V (A.erase j) w :=
      fun h => l (mem_sdiff.mp (cut h)).1
    have an : a ∉ used981 V (A.erase j) w := fun h => (mem_sdiff.mp (cut h)).2 ma
    obtain ⟨f,of',ef,sf⟩ := place1117 V _ w old i {a,v}
      (translate1117 _ _ _ (gaps i (sub m)) gi) (by
        intro z h;rw [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl
        · exact an
        exact away _ (holes _ mv))
    have dis1 : hub i ≠ a := fun l => disjoint_left.mp (net.dis mj (sub m) ji) ma (l ▸ hi)
    have dis2 : hub i ≠ v := fun l => disjoint_left.mp (net.clear i (sub m)) hi (l.symm ▸ hv)
    have dis3 : u ≠ a := fun l => disjoint_left.mp (net.clear j mj) ma (l ▸ hu)
    obtain ⟨g,og,eg,sg⟩ := place1117 V _ f of' j {hub i,u}
      (translate1117 _ _ _ (gaps j mj) gj) (by
        intro z h hz
        have l := sf hz
        simp only [mem_insert,mem_singleton] at h
        simp only [mem_union,mem_insert,mem_singleton] at l
        have h1 := away _ (free i m)
        have h2 := away _ (holes u mu)
        grind)
    have ee : insert j (insert i (A.erase j))=insert i A := by rw [insert_comm,insert_erase p]
    rw [ee] at og sg
    have cap (z) (l : z ∉ used981 V A w) (a1 : z ≠ hub i) (a2 : z ≠ u) (a3 : z ≠ a)
        (a4 : z ≠ v) : z ∉ used981 V (insert i A) g := by
      intro r
      have l' : z ∈ used981 V (insert i (A.erase j)) f :=
        (mem_union.mp (sg r)).resolve_left (by simp [a1,a2])
      exact away z l ((mem_union.mp (sf l')).resolve_left (by simp [a3,a4]))
    have next (k) (r : k ∈ C.erase i) : hub k ∉ used981 V (insert i A) g := by
      obtain ⟨ki,mk⟩ := mem_erase.mp r
      have kj : k ≠ j := fun l => nj (l ▸ blocked mk)
      have out := disjoint_left.mp (net.clear k (sub mk)) (loc _ mk)
      exact cap _ (free k mk)
        (fun l => disjoint_left.mp (net.dis (sub mk) (sub m) ki) (loc _ mk) (l.symm ▸ hi))
        (fun l => out (l.symm ▸ hu))
        (fun l => disjoint_left.mp (net.dis (sub mk) mj kj) (loc _ mk) (l.symm ▸ ma))
        (fun l => out (l.symm ▸ hv))
    have rem := card_erase_add_one m
    have jc := card_insert_le j J
    have fc := (card_insert_le u (insert v F)).trans (Nat.add_le_add_right (card_insert_le v F) _)
    have ret := ih (C.erase i) (erase_ssubset m) (fun _ l => sub (mem_of_mem_erase l))
      (fun _ l => loc _ (mem_of_mem_erase l)) (fun _ l => pop _ (mem_of_mem_erase l))
      (insert i A) g og next (insert j J) (insert u (insert v F))
      (fun _ l => mem_insert_of_mem (blocked (mem_of_mem_erase l))) (by omega) (by omega)
      (by
        intro k mk h
        simp only [mem_insert,not_or] at h
        obtain ⟨pk,rk⟩ := same k mk h.2
        have ki : k ≠ i := fun l => h.2 (l.symm ▸ blocked m)
        exact ⟨mem_insert_of_mem pk,by rw [eg k h.1,ef k ki,rk]⟩)
      (by
        intro z h
        simp only [mem_sdiff,mem_insert,not_or] at h
        exact cap _ (holes _ (mem_sdiff.mpr ⟨h.1,h.2.2.2⟩))
          (fun l => disjoint_left.mp (net.clear i (sub m)) hi (l ▸ h.1))
          h.2.1 (fun l => disjoint_left.mp (net.clear j mj) ma (l ▸ h.1)) h.2.2.1)
    rwa [union_insert,← insert_union,insert_erase m] at ret
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def reserve1119 (A : Finset (Fin n)) (R : Fin n → Finset (Fin n)) (Z : Finset (Fin n))
    (h : Fin n → Fin n) := A.biUnion fun i => if i ∈ Z then {h i} else R i

open scoped Classical in
theorem unseat1119 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (Z : Finset (Fin n)) (h : Fin n → Fin n) (S : Finset (Fin n))
    (size : S.card ≤ 2) (clear : Disjoint S (reserve1119 A (fun i => shift (V i) (w i)) Z h)) :
    ∃ C ⊆ Z, C ⊆ A ∧ C.card + (S ∩ (used981 V A w)ᶜ).card ≤ 2 ∧
      (∀ i ∈ C, h i ∉ S) ∧ (∀ z ∈ S, z ∉ used981 V (A \ C) w) := by
  let R := fun i => shift (V i) (w i)
  let C := A.filter fun i => (S ∩ R i).Nonempty
  have sub : C ⊆ A := filter_subset _ _
  have zc : C ⊆ Z := by
    intro i m
    obtain ⟨p,y,r⟩ := mem_filter.mp m
    obtain ⟨a,b⟩ := mem_inter.mp r
    by_contra q
    exact disjoint_left.mp clear a (mem_biUnion.mpr ⟨i,p,by rw [if_neg q];exact b⟩)
  refine ⟨C,zc,sub,?_,?_,?_⟩
  · let Q := fun i => S ∩ R i
    have sep : Set.PairwiseDisjoint (C : Set (Fin n)) Q :=
      fun _ p _ q e => (ok _ (sub p) _ (sub q) e).mono inter_subset_right inter_subset_right
    have u : C.biUnion Q ⊆ S ∩ used981 V A w := by
      intro y m
      obtain ⟨i,p,r⟩ := mem_biUnion.mp m
      obtain ⟨a,b⟩ := mem_inter.mp r
      exact mem_inter.mpr ⟨a,mem_biUnion.mpr ⟨i,sub p,b⟩⟩
    have c := card_le_card u
    rw [card_biUnion sep] at c
    have l := sum_le_sum (s:=C) (f:=fun _ => 1) (g:=fun i => (Q i).card)
      (fun i m => card_pos.mpr (mem_filter.mp m).2)
    rw [sum_const,smul_eq_mul,mul_one] at l
    have f : S ∩ (used981 V A w)ᶜ=S \ used981 V A w := by ext;simp
    rw [f]
    have := card_sdiff_add_card_inter S (used981 V A w)
    omega
  · intro i m a
    exact disjoint_left.mp clear a (mem_biUnion.mpr ⟨i,sub m,by rw [if_pos (zc m)];simp⟩)
  intro z m p
  obtain ⟨i,l,b⟩ := mem_biUnion.mp p
  obtain ⟨a,q⟩ := mem_sdiff.mp l
  exact q (mem_filter.mpr ⟨a,z,mem_inter.mpr ⟨m,b⟩⟩)

lemma free1119 (W : Finset (Fin n)) (d : Fin n) (cap : 2*W.card<n) :
    ∃ x, Disjoint ({x,x+d} : Finset (Fin n)) W := by
  have l := card_union_le W (shift W d)
  rw [shift_size] at l
  obtain ⟨x,_,m⟩ := exists_mem_notMem_of_card_lt_card
    (show (W ∪ shift W d).card < (univ : Finset (Fin n)).card by rw [card_univ,Fintype.card_fin];omega)
  simp only [mem_union,shift_mem,not_or] at m
  refine ⟨x,disjoint_left.mpr ?_⟩
  · intro y h g
    rw [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact m.1 g
    exact m.2 g
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem direct1120 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (miss : t ∉ A) (d : Fin n) (line : line36 d (V t))
    (D : Finset (Fin n)) (sub : D ⊆ A) (e : Fin n → Fin n) (gaps : ∀ i ∈ D, line36 (e i) (V i))
    (L : ℕ) (net : network1114 D (fun i => shift (V i) (w i)) (used981 V A w)ᶜ e L)
    (Z : Finset (Fin n)) (zd : Z ⊆ D) (hub : Fin n → Fin n)
    (loc : ∀ i ∈ Z, hub i ∈ shift (V i) (w i))
    (pop : ∀ i ∈ Z, 3*L+13 < (reaches1114 D (used981 V A w)ᶜ e (hub i)).card)
    (cap : 2*(reserve1119 A (fun i => shift (V i) (w i)) Z hub).card < n) :
    ∃ g, placed V (insert t A) g := by
  let R := fun i => shift (V i) (w i)
  let H := (used981 V A w)ᶜ
  obtain ⟨x,h⟩ := free1119 _ d cap
  let S : Finset (Fin n) := {x,x+d}
  obtain ⟨C,c,ca,b,protect,clear⟩ := unseat1119 V A w ok Z hub S
    (by simpa using card_insert_le x ({x+d} : Finset (Fin n))) h
  have old : placed V (A \ C) w := fun _ p _ q => ok _ (mem_sdiff.mp p).1 _ (mem_sdiff.mp q).1
  obtain ⟨f,p,same,cut⟩ := place1117 V _ w old t S (translate1117 _ _ _ line ⟨x,rfl⟩) clear
  have u : used981 V (A \ C) w ⊆ used981 V A w := by
    intro z m
    obtain ⟨j,l,g⟩ := mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨j,(mem_sdiff.mp l).1,g⟩
  have away (i) (m : i ∈ C) : hub i ∉ used981 V (insert t (A \ C)) f := by
    intro g
    obtain ⟨j,l,r⟩ := mem_biUnion.mp ((mem_union.mp (cut g)).resolve_left (protect i m))
    obtain ⟨a,q⟩ := mem_sdiff.mp l
    exact disjoint_left.mp (ok j a i (ca m) (fun l => q (l.symm ▸ m))) r (loc i (c m))
  have pack := restore1118 net V gaps hub 2 C (fun _ m => zd (c m)) (fun _ m => loc _ (c m))
    (fun i m => by have := pop i (c m);omega) _ f p away C (S ∩ H) (Finset.Subset.refl _)
    (by omega) (by unfold H;omega)
    (by
      intro i m q
      have ne : i ≠ t := fun k => miss (k ▸ sub m)
      exact ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨sub m,q⟩),by rw [same i ne]⟩)
    (by
      intro z m g
      obtain ⟨a,q⟩ := mem_sdiff.mp m
      rcases mem_union.mp (cut g) with r|r
      · exact q (mem_inter.mpr ⟨r,a⟩)
      exact mem_compl.mp a (u r))
  rwa [union_insert,union_sdiff_of_subset ca] at pack
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {D : Finset (Fin n)} {R : Fin n → Finset (Fin n)}
  {H : Finset (Fin n)} {e : Fin n → Fin n} {L : ℕ}

lemma reach1121 (net : network1114 D R H e L) (a b : Fin n → Fin n)
    (line : ∀ i ∈ D, R i={a i,b i}) (i : Fin n) (m : i ∈ D) :
    2*(D.filter fun j => i ∉ reaches1114 D H e (a j) ∧ i ∉ reaches1114 D H e (b j)).card ≤ L+4 := by
  let f := fun j => deficit1087 H (e i) (R j)
  let B := D.filter fun j => i ∉ reaches1114 D H e (a j) ∧ i ∉ reaches1114 D H e (b j)
  have pay (j) (mj : j ∈ B) : 2 ≤ f j := by
    obtain ⟨p,q,r⟩ := mem_filter.mp mj
    have out (z) (l : z ∈ R j) : z+e i ∉ H ∧ z+ -e i ∉ H := by
      rw [line j p,mem_insert,mem_singleton] at l
      simp only [reaches1114,mem_filter,m,true_and,not_or] at q r
      rcases l with h|h
      · rw [h,← sub_eq_add_neg]; exact q
      rw [h,← sub_eq_add_neg]; exact r
    have u : hit (R j) H (e i)=∅ := eq_empty_iff_forall_notMem.mpr
      fun _ h => (out _ (mem_filter.mp h).1).1 (mem_filter.mp h).2
    have v : hit (R j) H (-e i)=∅ := eq_empty_iff_forall_notMem.mpr
      fun _ h => (out _ (mem_filter.mp h).1).2 (mem_filter.mp h).2
    simp [f,deficit1087,net.size j p,cost,u,v]
  have z := (sum_le_sum pay).trans (sum_le_sum_of_subset (show B ⊆ D from filter_subset _ _))
  rw [sum_const,smul_eq_mul,mul_comm,← add_sum_erase _ _ m] at z
  have g : f i ≤ 2 := by unfold f deficit1087;split <;> omega
  have l : ∑ j ∈ D.erase i, f j ≤ L+2 := net.loss i m
  exact z.trans (by omega)

theorem popular1121 (net : network1114 D R H e L) (t : ℕ) :
    ∃ Z ⊆ D, ∃ h : Fin n → Fin n, (∀ i ∈ Z, h i ∈ R i) ∧
      (∀ i ∈ Z, t < (reaches1114 D H e (h i)).card) ∧
      2*((D.card-Z.card)*(D.card-2*t)) ≤ D.card*(L+4) := by
  have pick (i : Fin n) : ∃ a, i ∈ D → R i={a,a+e i} := by
    by_cases m : i ∈ D
    · obtain ⟨a,p⟩ := net.line i m
      exact ⟨a,fun _ => p⟩
    exact ⟨0,fun c => (m c).elim⟩
  choose a ha using pick
  let b := fun i => a i+e i
  let left := fun i => reaches1114 D H e (a i)
  let right := fun i => reaches1114 D H e (b i)
  let B := D.filter fun j => (left j).card ≤ t ∧ (right j).card ≤ t
  let h := fun i => if (left i).card ≤ t then b i else a i
  have q := popular874 D left right t L (reach1121 net a b ha)
  have l : B ⊆ D := filter_subset _ _
  refine ⟨D \ B,sdiff_subset,h,?_,?_,?_⟩
  · intro i m
    rw [ha i (mem_sdiff.mp m).1]
    unfold h b
    split <;> simp
  · intro i m
    obtain ⟨p,r⟩ := mem_sdiff.mp m
    unfold h
    split
    next c =>
      exact lt_of_not_ge (fun g => r (mem_filter.mpr ⟨p,c,g⟩))
    next c => exact lt_of_not_ge c
  rw [show D.card-(D \ B).card=B.card by have := card_sdiff_add_card_eq_card l;omega]
  exact q
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def rows1122 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) :=
  A.filter fun i => (V i).card=2

omit [NeZero n] in
lemma count1122 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) :
    (rows1122 V A).card + (waiting1094 V A).card = ∑ i, pair953 (V i).card := by
  have c : (rows1122 V A).card = ∑ i ∈ A, pair953 (V i).card := by rw [rows1122,card_filter];rfl
  have f : waiting1094 V A = Aᶜ.filter fun i => (V i).card=2 := by ext;simp [waiting1094,and_comm]
  rw [c,f,card_filter]
  exact sum_add_sum_compl A (fun i => pair953 (V i).card)

lemma room1122 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n))
    (large : ∀ i ∈ A, 2 ≤ (V i).card) (w : Fin n → Fin n) (Z : Finset (Fin n))
    (sub : Z ⊆ rows1122 V A) (hub : Fin n → Fin n) :
    (reserve1119 A (fun i => shift (V i) (w i)) Z hub).card + Z.card ≤
      (∑ i, big953 (V i).card)+2*(rows1122 V A).card := by
  let R := fun i => if i ∈ Z then ({hub i} : Finset (Fin n)) else shift (V i) (w i)
  have pay (i) (m : i ∈ A) :
      (R i).card + (if i ∈ Z then 1 else 0) = big953 (V i).card + 2*pair953 (V i).card := by
    have := large i m
    by_cases h : i ∈ Z
    · simp [R,h,(mem_filter.mp (sub h)).2,big953,pair953]
    rw [show R i=shift (V i) (w i) from if_neg h,shift_size,if_neg h]
    unfold big953 pair953
    split_ifs <;> omega
  have a : Z ⊆ A := sub.trans (filter_subset _ _)
  have b := sum_congr rfl pay
  rw [sum_add_distrib,sum_add_distrib,← card_filter,filter_mem_eq_inter,inter_eq_right.mpr a,← mul_sum] at b
  have le := sum_le_sum_of_subset (f:=fun i => big953 (V i).card) (subset_univ A)
  have c : (rows1122 V A).card = ∑ i ∈ A, pair953 (V i).card := by rw [rows1122,card_filter];rfl
  rw [c]
  exact (Nat.add_le_add_right (card_biUnion_le (s:=A) (t:=R)) _).trans (by omega)

lemma few1122 (a u t L : ℕ) (pos : 0 < a) (cap : 3*t ≤ a)
    (bound : 2*(u*(a-2*t)) ≤ a*(L+4)) : 2*u ≤ 3*(L+4) := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    a*(2*u) ≤ (3*(a-2*t))*(2*u) := Nat.mul_le_mul_right _ (by omega)
    _ = 3*(2*(u*(a-2*t))) := by ring
    _ ≤ 3*(a*(L+4)) := Nat.mul_le_mul_left 3 bound
    _ = a*(3*(L+4)) := by ring
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

noncomputable def exceptional1123 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n))
    (w : Fin n → Fin n) (d : Fin n) :=
  (rows1122 V A \ idle1101 V A w d).filter fun i => rank1093 (V i) ≠ 3

theorem solve1123 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (ex : excess1095 V A t w d) (ordinary : rank1093 (V t)=3)
    (small : 25*(exceptional1123 V A w d).card ≤ 3*(∑ i, pair953 (V i).card)) :
    ∃ g, placed V (insert t A) g := by
  classical
  by_contra no
  let B := ∑ i, big953 (V i).card
  let p := ∑ i, pair953 (V i).card
  let W := ∑ i, wt944 (V i).card
  let r := (waiting1094 V A).card
  let L := W+2-(2*n+6*r)
  have short : 2*n+6*r+shortfall1094 V A w d ≤ W+2 := by
    simpa only [excess1095,ordinary,show orbitWidth1093 3=5 from rfl,ordinary1088] using ex
  have eq : L+6*r+2*n=W+2 := by unfold L;omega
  have price : 250*W ≤ 500*n+17*p := budget.2.2.1.le
  have room : 50*B+56*p+100*W+50*(∑ i, extra953 (V i).card)<225*n := budget.2.2.2.1
  have pos : 0 < r := card_pos.mpr
    ⟨t,mem_filter.mpr ⟨mem_univ _,stage.2.2.2.1,stage.2.2.1⟩⟩
  let Q := rows1122 V A
  let I := idle1101 V A w d
  let E := exceptional1123 V A w d
  let D := (Q \ I) \ E
  have iq : I ⊆ Q := by
    intro i m
    obtain ⟨p,h,_⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨p,h⟩
  have part : D.card+E.card+I.card+r=p := by
    have e : E ⊆ Q \ I := filter_subset _ _
    unfold D
    rw [card_sdiff_add_card_eq_card e,card_sdiff_add_card_eq_card iq]
    exact count1122 V A
  have idle : 2*I.card ≤ L := (idleBound1101 V A w d).trans (by omega)
  change 25*E.card ≤ 3*p at small
  have enough : 3*(3*L+13) ≤ D.card := by omega
  have dq : D ⊆ Q := fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have sub : D ⊆ A := dq.trans (filter_subset _ _)
  have two (i) (m : i ∈ D) := (mem_filter.mp (dq m)).2
  have ord (i) (m : i ∈ D) : rank1093 (V i)=3 := by
    by_contra h
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,h⟩)
  have touch (i) (m : i ∈ D) : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d :=
    Nat.pos_of_ne_zero fun g => (mem_sdiff.mp (mem_sdiff.mp m).1).2 (mem_filter.mpr ⟨sub m,two i m,g⟩)
  have pick (i : Fin n) : ∃ e, i ∈ D → line36 e (V i) := by
    by_cases h : i ∈ D
    · obtain ⟨y,e,g,_⟩ := pair1092 _ (two i h)
      exact ⟨e,fun _ => ⟨y,g⟩⟩
    exact ⟨0,fun c => (h c).elim⟩
  choose e gaps using pick
  have net := networkOf1114 V budget A t stage w ok x d line no D sub two ord touch e gaps L eq
  obtain ⟨Z,zd,h,loc,pop,b⟩ := popular1121 net (3*L+13)
  have poor := few1122 _ _ _ _ (by omega : 0 < D.card) enough b
  apply no
  refine direct1120 V A t w ok stage.2.2.1 d ⟨x,line⟩ D sub e gaps L net Z zd h loc pop ?_
  have cap := room1122 V A stage.1 w Z (zd.trans dq) h
  have total : Q.card+r=p := count1122 V A
  change _ + Z.card ≤ B+2*Q.card at cap
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma odd1124 (odd : n%2 ≠ 0) (S : Finset (Fin n)) (x d : Fin n) (line : S={x,x+d})
    (third : d+d+d ≠ 0) : rank1093 S=3 := by
  have div (y : Fin n) (h : 2 • y = 0) : y=0 := by
    have z : n • y = 0 := by
      apply Fin.ext
      rw [val974,Nat.mul_mod_right,Fin.val_zero]
    conv_lhs at z =>
      arg 1
      rw [show n=n/2*2+1 by omega]
    rwa [add_smul,mul_smul,h,smul_zero,zero_add,one_smul] at z
  have a : 4 • d ≠ 0 := by
    intro h
    have q := div d (div (2 • d) (by rw [← mul_smul];exact h))
    exact third (by simp [q])
  have b : 8 • d ≠ 0 := fun h => a (div (4 • d) (by rw [← mul_smul];exact h))
  have c : 6 • d ≠ 0 := fun h => third (div (d+d+d) (by rw [show 2 • (d+d+d)=6 • d by abel,h]))
  rw [rank1093,if_neg (mt (stride1093 _ _ _ line 4).mp a),
    if_neg (mt (stride1093 _ _ _ line 8).mp b),if_neg (mt (stride1093 _ _ _ line 6).mp c)]

theorem oddLate1124 (odd : n%2 ≠ 0) : late1097 n := by
  intro V _ budget _ A t w x d stage ok line _ third ex
  by_contra no
  have ord := odd1124 odd _ _ _ line third
  refine no (solve1123 V budget A t stage w ok x d line ex ord ?_)
  have eq : exceptional1123 V A w d=∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i m => ?_
    obtain ⟨p,h⟩ := mem_filter.mp m
    obtain ⟨a,b⟩ := mem_sdiff.mp p
    obtain ⟨l,size⟩ := mem_filter.mp a
    obtain ⟨y,e,g,_⟩ := pair1092 _ size
    have touch : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d :=
      Nat.pos_of_ne_zero fun u => b (mem_filter.mpr ⟨l,size,u⟩)
    exact h (odd1124 odd _ _ _ g (active1113 V budget A t stage w ok x d line no i l size touch y e g).1)
  simp [eq]

theorem oddHorizontal1124 (odd : n%2 ≠ 0) : horizontal955 n := horiz1097 (oddLate1124 odd)

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def balance903 (D : Finset G) (t : G) (U : Finset G) : Prop :=
  ∀ a : G, (∑ x ∈ U, if x-a ∈ D then 1 else 0 : ℕ) =
    ∑ x ∈ U, if x-a+t ∈ D then 1 else 0

theorem whole903 [Fintype G] (D : Finset G) (t : G) :
    balance903 D t univ := by
  intro a
  have tr := Equiv.sum_comp (Equiv.addRight t) (fun x => if x-a ∈ D then (1:ℕ) else 0)
  rw [← tr]
  exact sum_congr rfl fun x _ => by
    change (if x+t-a ∈ D then (1:ℕ) else 0) = _
    rw [show x+t-a=x-a+t by abel]

theorem balance903.diff {D U V : Finset G} {t : G} (h : balance903 D t U)
    (k : balance903 D t V) (sub : V ⊆ U) : balance903 D t (U \ V) := by
  intro a
  have h1 := sum_sdiff sub (f := fun x => if x-a ∈ D then (1:ℕ) else 0)
  have h2 := sum_sdiff sub (f := fun x => if x-a+t ∈ D then (1:ℕ) else 0)
  exact Nat.add_right_cancel (h1.trans ((h a).trans (by rw [k a]; exact h2.symm)))

def closed903 (D : Finset G) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x-y+z ∈ D

theorem edge903 {D : Finset G} {t : G} (ht : t ∈ D) (neg : ∀ x ∈ D, -x ∈ D)
    (cl : closed903 D) (zero : 0 ∉ D) (x y : G) (gap : y-x ∈ D) :
    balance903 D t {x,y} := by
  have ne : x ≠ y := by rintro rfl; simp [zero] at gap
  intro a
  have e : y-a+t ∈ D ↔ x-a ∈ D := by
    constructor
    · intro h
      convert cl _ h _ gap _ (neg _ ht) using 1
      abel
    · intro h
      convert cl _ h _ (neg _ gap) _ ht using 1
      abel
  have f : x-a+t ∈ D ↔ y-a ∈ D := by
    constructor
    · intro h
      convert cl _ h _ ht _ gap using 1
      abel
    · intro h
      convert cl _ h _ gap _ ht using 1
      abel
  simp only [sum_insert (show x ∉ ({y} : Finset G) by simpa),sum_singleton,e,f]
  exact add_comm _ _

inductive Tiled903 (D : Finset G) : Finset G → Prop
  | empty : Tiled903 D ∅
  | more {U : Finset G} (x y : G) (gap : y-x ∈ D) (outside : Disjoint {x,y} U)
      (rest : Tiled903 D U) : Tiled903 D ({x,y} ∪ U)

theorem tile903 {D : Finset G} {t : G} (ht : t ∈ D) (neg : ∀ x ∈ D, -x ∈ D)
    (cl : closed903 D) (zero : 0 ∉ D) (U : Finset G) (bal : balance903 D t U) :
    Tiled903 D U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h|⟨x,hx⟩
    · rw [h]; exact .empty
    have e := bal x
    simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at e
    have n : (U.filter fun y => y-x ∈ D).Nonempty := by
      rw [← card_pos,e]
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by simpa using ht⟩⟩
    obtain ⟨y,hy⟩ := n
    obtain ⟨hy,g⟩ := mem_filter.mp hy
    have sub : ({x,y} : Finset G) ⊆ U := insert_subset hx (singleton_subset_iff.mpr hy)
    have lt : U \ {x,y} ⊂ U :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 (by simp)⟩
    have rest := ih _ lt (bal.diff (edge903 ht neg cl zero x y g) sub)
    have h := Tiled903.more x y g (disjoint_left.mpr fun _ h h1 => (mem_sdiff.mp h1).2 h) rest
    rwa [union_sdiff_of_subset sub] at h
theorem complete903 [Fintype G] {I : Type*} [DecidableEq I] {D : Finset G} {t : G}
    (ht : t ∈ D) (neg : ∀ x ∈ D, -x ∈ D) (cl : closed903 D) (zero : 0 ∉ D)
    {A : Finset I} {d : I → G} {P : I → Finset G}
    (installed : MatchingOn A d univ P) (good : ∀ i ∈ A, d i ∈ D) :
    Tiled903 D (univ \ A.biUnion P) := by
  apply tile903 ht neg cl zero
  refine (whole903 D t).diff ?_ (subset_univ _)
  intro z
  have dis : Set.PairwiseDisjoint (A : Set I) P :=
    fun i hi j hj h => installed.2 i hi j hj h
  rw [sum_biUnion dis, sum_biUnion dis]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨x,hx⟩ := (installed.1 i hi).1
  rw [hx]
  exact edge903 ht neg cl zero x (x+d i) (by simpa using good i hi) z
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def colors910 (g : G) : Finset G := {g,-g,g+g+g,-(g+g+g)}

theorem neg910 (g : G) : ∀ x ∈ colors910 g, -x ∈ colors910 g := by
  intro x hx
  simp only [colors910,mem_insert,mem_singleton] at *
  rcases hx with rfl|rfl|rfl|rfl <;> simp

theorem closed910 {g : G} (period : (g+g+g)+(g+g+g)=0 ∨
    (g+g+g+g)+(g+g+g+g)=0) : closed903 (colors910 g) := by
  have up (x : G) (hx : x ∈ colors910 g) : x+(g+g) ∈ colors910 g := by
    simp only [colors910,mem_insert,mem_singleton] at *
    rcases hx with rfl|rfl|rfl|rfl
    · right; right; left; abel
    · left; abel
    · rcases period with h|h
      · right; left
        calc
          _ = (g+g+g)+(g+g+g)-g := by abel
          _ = -g := by rw [h,zero_sub]
      · right; right; right
        calc
          _ = (g+g+g+g)+(g+g+g+g)-(g+g+g) := by abel
          _ = -(g+g+g) := by rw [h,zero_sub]
    · right; left; abel
  have down (x : G) (hx : x ∈ colors910 g) : x-(g+g) ∈ colors910 g := by
    convert neg910 g _ (up _ (neg910 g x hx)) using 1
    abel
  have jump (x y : G) (hx : x ∈ colors910 g) (hy : y ∈ colors910 g) :
      x-g+y ∈ colors910 g := by
    simp only [colors910,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · simpa using hx
    · convert down x hx using 1; abel
    · convert up x hx using 1; abel
    · convert down _ (down x hx) using 1; abel
  intro x hx y hy z hz
  convert jump _ z (up _ (jump x _ hx (neg910 g _ hy))) hz using 1
  abel
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem third900 (H : Finset G) (s t q : G)
    (half : q+q=0) (three : s+s+s=q)
    (hs : ∀ x ∈ H, x+s ∉ H) (ht : ∀ x ∈ H, x+t ∉ H)
    (hqt : ∀ x ∈ H, x+(t+q) ∉ H) : 3*H.card ≤ Fintype.card G := by
  let h (x : G) : ℕ := if x ∈ H then 1 else 0
  let f (x : G) := h x + h (x+q)
  let g (x : G) := f x + f (x+t)
  have per (x : G) : f (x+q) = f x := by
    unfold f
    rw [add_assoc x q q,half,add_zero,add_comm]
  have zero (x : G) : f x = 0 ∨ f (x+t) = 0 := by
    by_cases hx : x ∈ H
    · right
      simp only [f,h,if_neg (ht x hx), add_assoc, if_neg (hqt x hx),add_zero]
    by_cases hx' : x+q ∈ H
    · right
      have a : x+t ∉ H := by
        have u := hqt _ hx'
        rwa [show x+q+(t+q)=x+t by rw [add_add_add_comm,half,add_zero]] at u
      have b : x+t+q ∉ H := by rw [add_right_comm]; exact ht _ hx'
      simp only [f,h,if_neg a,if_neg b,add_zero]
    · left; simp [f,h,hx,hx']
  have step (x : G) : f x + f (x+s) ≤ 2 := by
    have one (y : G) : h y + h (y+s) ≤ 1 := by
      by_cases hy : y ∈ H
      · simp [h,hy,hs y hy]
      · simp only [h,if_neg hy,zero_add]; split <;> omega
    have a := one x
    have b := one (x+q)
    rw [add_right_comm x q s] at b
    unfold f
    omega
  have tri (x : G) : f x + f (x+s+s) ≤ 2 := by
    have a := step (x+s+s)
    rw [show x+s+s+s=x+q by rw [← three]; abel, per] at a
    omega
  have bound (x : G) : g x + g (x+s) + g (x+s+s) ≤ 4 := by
    have a := step x
    have b := step (x+s)
    have c := tri x
    have d := step (x+t)
    have e := step (x+t+s)
    have k := tri (x+t)
    rw [add_right_comm x t s] at d e k
    rw [add_right_comm (x+s) t s] at e k
    unfold g
    rcases zero x with u|u <;> rcases zero (x+s) with v|v <;>
      rcases zero (x+s+s) with w|w <;> omega
  have tr (v : G → ℕ) (u : G) : ∑ x, v (x+u) = ∑ x, v x :=
    Equiv.sum_comp (Equiv.addRight u) v
  have hh : ∑ x, h x = H.card := by
    simp [h]
  have hf : ∑ x, f x = 2*H.card := by
    simp only [f,sum_add_distrib,tr h q,hh,two_mul]
  have hg : ∑ x, g x = 4*H.card := by
    simp only [g,sum_add_distrib,tr f t,hf]
    omega
  have z := sum_le_sum (s := (univ : Finset G)) (fun x _ => bound x)
  simp only [sum_add_distrib,add_assoc,tr g s,tr g (s+s),hg,sum_const,
    card_univ,smul_eq_mul] at z
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma count1126 (D W Y : Finset (Fin n)) (zero : 0 ∉ D)
    (quiet : ∀ x ∈ Y, ∀ e ∈ D, x+e ∉ Y) (tiles : Tiled903 D W) :
    2*(Y ∩ W).card ≤ W.card := by
  induction tiles with
  | empty => simp
  | @more U x y gap sep rest ih =>
    have ne : x ≠ y := by rintro rfl;exact zero (by simpa using gap)
    have l : (Y ∩ {x,y}).card ≤ 1 := by
      by_cases m : x ∈ Y
      · have q : y ∉ Y := by simpa using quiet x m (y-x) gap
        have h : Y ∩ {x,y} ⊆ {x} := by intro z p; simp only [mem_inter,mem_insert,mem_singleton] at p ⊢; grind
        simpa using card_le_card h
      have h : Y ∩ {x,y} ⊆ {y} := by intro z p; simp only [mem_inter,mem_insert,mem_singleton] at p ⊢; grind
      simpa using card_le_card h
    rw [inter_union_distrib_left,card_union_of_disjoint sep,card_pair ne]
    have := card_union_le (Y ∩ {x,y}) (Y ∩ U)
    omega

lemma allowed1126 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (K : Finset (Fin n)) (sub : K ⊆ rows1122 V A)
    (D : Finset (Fin n)) (t : Fin n) (mt : t ∈ D)
    (neg : ∀ x ∈ D, -x ∈ D) (cl : closed903 D) (zero : 0 ∉ D)
    (good : ∀ i ∈ K, ∃ d ∈ D, line36 d (V i))
    (Y : Finset (Fin n)) (vac : Y ⊆ (used981 V A w)ᶜ)
    (quiet : ∀ x ∈ Y, ∀ e ∈ D, x+e ∉ Y) :
    2*(Y.card+K.card) ≤ n := by
  let R := fun i => shift (V i) (w i)
  have pick (i : Fin n) : ∃ d, i ∈ K → d ∈ D ∧ line36 d (R i) := by
    by_cases h : i ∈ K
    · obtain ⟨d,a,p⟩ := good i h
      exact ⟨d,fun _ => ⟨a,copy1105 _ _ p _⟩⟩
    exact ⟨0,fun c => (h c).elim⟩
  choose e he using pick
  have ka : K ⊆ A := sub.trans (filter_subset _ _)
  have placed' : MatchingOn K e univ R :=
    ⟨fun i m => ⟨(he i m).2,subset_univ _⟩,fun i m j p => ok i (ka m) j (ka p)⟩
  have tiles := complete903 mt neg cl zero placed' (fun i m => (he i m).1)
  have bound := count1126 D _ Y zero quiet tiles
  have cut : Y ⊆ univ \ K.biUnion R := by
    intro x h
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro l
    obtain ⟨i,m,p⟩ := mem_biUnion.mp l
    exact mem_compl.mp (vac h) (mem_biUnion.mpr ⟨i,ka m,p⟩)
  rw [inter_eq_left.mpr cut] at bound
  have sz := card_sdiff_add_card_eq_card (subset_univ (K.biUnion R))
  have s : (K.biUnion R).card=K.card*2 := by
    rw [card_biUnion (show Set.PairwiseDisjoint (K : Set (Fin n)) R from
      fun _ p _ q => ok _ (ka p) _ (ka q))]
    rw [sum_congr rfl (g:=fun _ => 2) (fun i m => (shift_size (V i) (w i)).trans
      (mem_filter.mp (sub m)).2),sum_const,smul_eq_mul]
  rw [s,card_univ,Fintype.card_fin] at sz
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def rich1127 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n) (d : Fin n) :=
  (rows1122 V A).filter fun i => 2 ≤ cost (shift (V i) (w i)) (used981 V A w)ᶜ d

lemma poor1127 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n) (d : Fin n) :
    (rows1122 V A).card ≤ (rich1127 V A w d).card + shortfall1094 V A w d := by
  let Q := rows1122 V A
  let K := rich1127 V A w d
  let B := Q \ K
  have sub : B ⊆ A := sdiff_subset.trans (filter_subset _ _)
  have pay (i) (m : i ∈ B) :
      1 ≤ deficit1087 (used981 V A w)ᶜ d (shift (V i) (w i)) := by
    obtain ⟨p,h⟩ := mem_sdiff.mp m
    have low : ¬2 ≤ cost (shift (V i) (w i)) (used981 V A w)ᶜ d := fun a => h (mem_filter.mpr ⟨p,a⟩)
    rw [deficit1087,if_pos ((shift_size _ _).trans (mem_filter.mp p).2)]
    omega
  have b := (sum_le_sum pay).trans (sum_le_sum_of_subset sub)
  rw [sum_const,smul_eq_mul,mul_one] at b
  rw [← card_sdiff_add_card_eq_card (show rich1127 V A w d ⊆ rows1122 V A from filter_subset _ _),add_comm]
  exact Nat.add_le_add_left b _

lemma high1127 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (third : d+d+d ≠ 0) (no : ¬∃ g, placed V (insert t A) g)
    (i : Fin n) (m : i ∈ rich1127 V A w d) : ¬line36 d (V i) := by
  obtain ⟨p,h⟩ := mem_filter.mp m
  have a := (mem_filter.mp p).1
  intro l
  have z := slide1105 _ (used981 V A w) _ x d line
    (fun _ q => mem_biUnion.mpr ⟨i,a,q⟩) ((stuck981 V A w ok t no).2 i a)
    (copy1105 _ d l (w i)) third
  omega

lemma slack1127 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (d : Fin n) (ex : excess1095 V A t w d)
    (rk : rank1093 (V t)=1 ∨ rank1093 (V t)=2) :
    n+4 < 2*((used981 V A w)ᶜ.card + (rich1127 V A w d).card) := by
  let B := ∑ i, big953 (V i).card
  let p := ∑ i, pair953 (V i).card
  let Q := rows1122 V A
  have mass : (used981 V A w).card ≤ B+2*Q.card := by
    unfold used981
    rw [used_size V A w ok]
    have eq (i) (m : i ∈ A) : (V i).card=big953 (V i).card + 2*pair953 (V i).card := by
      have := stage.1 i m
      unfold big953 pair953
      split_ifs <;> omega
    rw [sum_congr rfl eq,sum_add_distrib,← mul_sum]
    have c : Q.card=∑ i ∈ A, pair953 (V i).card := by rw [show Q=rows1122 V A from rfl,rows1122,card_filter];rfl
    rw [c]
    exact Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ A)) _
  have top : 10*B + 11*p + 10*(∑ i, wt944 (V i).card) + 10*(∑ i, middle953 (V i).card) < 25*n :=
    budget.2.2.2.2.1
  have low : 0 < (waiting1094 V A).card := card_pos.mpr
    ⟨t,mem_filter.mpr ⟨mem_univ _,stage.2.2.2.1,stage.2.2.1⟩⟩
  have pay (j) : wt1087 (orbitWidth1093 (rank1093 (V t))) j ≤ wt944 j + middle953 j := by
    rcases rk with a|a
    · rw [a,show orbitWidth1093 1=4 by rfl,(scale1094 j).2]
      unfold extra953 middle953
      split_ifs <;> omega
    rw [a,show orbitWidth1093 2=3 by rfl,(scale1094 j).1]
  have z := sum_le_sum (s:=univ) (fun i _ => pay (V i).card)
  rw [sum_add_distrib] at z
  have b := poor1127 V A w d
  have eq : Q.card+(waiting1094 V A).card=p := count1122 V A
  unfold Q at mass eq
  unfold excess1095 at ex
  rw [card_compl, Fintype.card_fin]
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma either1128 (x y : Fin n) (hy : y ≠ 0) (a : 2 • x=0) (b : 2 • y=0) :
    x=0 ∨ x=y := by
  by_cases h : x=0
  · exact .inl h
  exact .inr (unique1040 _ _ h hy a b)

lemma four1128 (x y : Fin n) (hy : y+y ≠ 0) (a : 4 • x=0) (b : 4 • y=0) :
    x=0 ∨ x=y+y ∨ x=y ∨ x= -y := by
  have two : 2 • (y+y)=0 := by rwa [show 2 • (y+y)=4 • y by abel]
  rcases either1128 (x+x) (y+y) hy (by rwa [show 2 • (x+x)=4 • x by abel]) two with l|l
  · exact (either1128 x (y+y) hy (by rwa [two_smul]) two).imp_right .inl
  have p : 2 • (x-y)=0 := by rw [two_smul,show x-y+(x-y)=x+x-(y+y) by abel,l,sub_self]
  rcases either1128 (x-y) (y+y) hy p two with e|e
  · exact .inr (.inr (.inl (sub_eq_zero.mp e)))
  right;right;right
  rw [sub_eq_iff_eq_add.mp e,← add_eq_zero_iff_eq_neg,show y+y+y+y=4 • y by abel,b]

lemma options1128 (d e : Fin n) (nz : 4 • d ≠ 0) (k : 8 • d=0) (ne : e ≠ 0) (h : 8 • e=0) :
    e=d ∨ e= -d ∨ e=d+d ∨ e= -(d+d) ∨ e=d+d+d ∨ e= -(d+d+d) ∨ e=4 • d := by
  have q : 2 • (4 • d)=0 := by rw [← mul_smul];exact k
  have a : d+d+(d+d) ≠ 0 := by rwa [show d+d+(d+d)=4 • d by abel]
  have b : 4 • (d+d)=0 := by rwa [show 4 • (d+d)=8 • d by abel]
  rcases either1128 (4 • e) (4 • d) nz (by rw [← mul_smul];exact h) q with z|z
  · have l := four1128 e (d+d) a z b
    rw [show d+d+(d+d)=4 • d by abel] at l
    tauto
  have f : 4 • (e-d)=0 := by rw [smul_sub,z,sub_self]
  rcases four1128 (e-d) (d+d) a f b with r|r|r|r
  · exact .inl (sub_eq_zero.mp r)
  · right;right;right;right;right;left
    rw [sub_eq_iff_eq_add.mp r,← add_eq_zero_iff_eq_neg,
      show d+d+(d+d)+d+(d+d+d)=8 • d by abel,k]
  · right;right;right;right;left
    exact sub_eq_iff_eq_add.mp r
  right;left;rw [sub_eq_iff_eq_add.mp r];abel
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma bad1129 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (K : Finset (Fin n)) (sub : K ⊆ rows1122 V A)
    (D : Finset (Fin n)) (t : Fin n) (mt : t ∈ D)
    (neg : ∀ x ∈ D, -x ∈ D) (cl : closed903 D) (zero : 0 ∉ D)
    (good : ∀ i ∈ K, ∃ d ∈ D, line36 d (V i))
    (d e : Fin n) (fail : ∀ x ∈ (used981 V A w)ᶜ, x+d ∉ (used981 V A w)ᶜ)
    (rare : scarce1108 (used981 V A w)ᶜ e)
    (rangeD : ∀ u ∈ D, u=d ∨ u= -d ∨ u=e ∨ u= -e) :
    2*((used981 V A w)ᶜ.card+K.card) ≤ n+4 := by
  let H := (used981 V A w)ᶜ
  let Y := H \ starts H e
  have quiet (x) (m : x ∈ Y) (u) (p : u ∈ D) : x+u ∉ Y := by
    intro g
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    obtain ⟨l,r⟩ := mem_sdiff.mp g
    rcases rangeD u p with y|y|y|y
    · exact fail x a (by rwa [y] at l)
    · exact fail _ l (by rw [y,neg_add_cancel_right];exact a)
    · exact b (mem_filter.mpr ⟨a,by rwa [y] at l⟩)
    exact r (mem_filter.mpr ⟨l,by rw [y,neg_add_cancel_right];exact a⟩)
  have z := allowed1126 V A w ok K sub D t mt neg cl zero good Y sdiff_subset quiet
  have l : Y.card+(starts H e).card=H.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  change (starts H e).card ≤ 2 at rare
  change 2*(H.card+K.card) ≤ _
  omega

lemma one1129 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (K : Finset (Fin n)) (sub : K ⊆ rows1122 V A)
    (d q : Fin n) (nz : q ≠ 0) (half : 2 • q=0)
    (fail : ∀ x ∈ (used981 V A w)ᶜ, x+d ∉ (used981 V A w)ᶜ)
    (rare : scarce1108 (used981 V A w)ᶜ q)
    (only : ∀ i ∈ K, line36 q (V i)) :
    2*((used981 V A w)ᶜ.card+K.card) ≤ n+4 := by
  apply bad1129 V A w ok K sub {q} q (mem_singleton_self _) _ _ _ _ d q fail rare
  · intro u m;exact .inr (.inr (.inl (mem_singleton.mp m)))
  · intro u m
    rw [mem_singleton.mp m,mem_singleton,neg_eq_iff_add_eq_zero]
    rwa [two_smul] at half
  · intro a h b g c f
    rw [mem_singleton.mp h,mem_singleton.mp g,mem_singleton.mp f,sub_self,zero_add]
    simp
  · simp [nz.symm]
  exact fun i m => ⟨q,mem_singleton_self _,only i m⟩

lemma both1129 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (K : Finset (Fin n)) (sub : K ⊆ rows1122 V A)
    (d : Fin n) (nz : d ≠ 0) (third : d+d+d ≠ 0) (per : 6 • d=0 ∨ 8 • d=0)
    (fail : ∀ x ∈ (used981 V A w)ᶜ, x+d ∉ (used981 V A w)ᶜ)
    (rare : scarce1108 (used981 V A w)ᶜ (d+d+d))
    (only : ∀ i ∈ K, line36 (d+d+d) (V i)) :
    2*((used981 V A w)ᶜ.card+K.card) ≤ n+4 := by
  have cl : closed903 (colors910 d) := closed910 (by
    rw [show d+d+d+(d+d+d)=6 • d by abel,show d+d+d+d+(d+d+d+d)=8 • d by abel]; exact per)
  have zero : 0 ∉ colors910 d := by simp only [colors910,mem_insert,mem_singleton,eq_neg_iff_add_eq_zero,zero_add];tauto
  exact bad1129 V A w ok K sub _ d (by simp [colors910]) (neg910 d) cl zero
    (fun i m => ⟨d+d+d,by simp [colors910],only i m⟩) d _ fail rare
    (by intro u m;simpa [colors910] using m)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma half1130 (H : Finset (Fin n)) (d : Fin n) (fail : ∀ x ∈ H, x+d ∉ H) : 2*H.card ≤ n := by
  have sep : Disjoint H (shift H d) := disjoint_left.mpr fun _ m p => fail _ m ((shift_mem _ _ _).mp p)
  have l := card_le_univ (H ∪ shift H d)
  rwa [card_union_of_disjoint sep,shift_size,← two_mul,Fintype.card_fin] at l

lemma period1130 (S : Finset (Fin n)) (k : rank1093 S ≤ 1) : rigid975 S 8 := by
  by_cases a : rigid975 S 4
  · intro x m y p
    rw [show (8:ℕ)=2*4 from rfl,mul_smul,a x m y p,smul_zero]
  by_contra b
  rw [rank1093,if_neg a,if_neg b] at k
  split at k <;> omega

theorem eight1130 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (nz : d ≠ 0) (third : d+d+d ≠ 0)
    (ex : excess1095 V A t w d) (rk : rank1093 (V t)=1) :
    ∃ g, placed V (insert t A) g := by
  by_contra no
  let K := rich1127 V A w d
  let H := (used981 V A w)ᶜ
  have sub : K ⊆ rows1122 V A := filter_subset _ _
  have bound : n+4 < 2*(H.card+K.card) := slack1127 V budget A t stage w ok d ex (.inl rk)
  have nz4 : 4 • d ≠ 0 := by
    intro g
    rw [rank1093,if_pos ((stride1093 _ _ _ line 4).mpr g)] at rk
    omega
  have kd := (stride1093 _ _ _ line 8).mp (period1130 _ rk.le)
  have fail := edge1086 _ _ _ _ line (stuck981 V A w ok t no).1
  obtain ⟨many,rare,spread⟩ := spread1109 V budget A t stage w ok x d line no
  have options (i) (m : i ∈ K) :
      (line36 (4 • d) (V i) ∧ scarce1108 H (4 • d)) ∨
      (line36 (d+d+d) (V i) ∧ scarce1108 H (d+d+d)) := by
    obtain ⟨p,h⟩ := mem_filter.mp m
    obtain ⟨l,size⟩ := mem_filter.mp p
    obtain ⟨y,e,g,ne⟩ := pair1092 _ size
    have old := (stage.2.2.2.2.2 i l size).trans rk.le
    have b := (stride1093 _ _ _ g 8).mp (period1130 _ old)
    have f (u) (r : line36 u (V i)) := spread i l size (by omega) u r
    have skip := high1127 V A t w ok x d line third no i m
    have skip2 := sumfree1109 many rare rare
    rcases options1128 d e nz4 kd ne b with r|r|r|r|r|r|r <;> rw [r] at g
    · exact (skip ⟨y,g⟩).elim
    · exact (skip (reverse1114 _ _ ⟨y,g⟩)).elim
    · exact (skip2 (f _ ⟨y,g⟩)).elim
    · exact (skip2 (f _ (reverse1114 _ _ ⟨y,g⟩))).elim
    · exact .inr ⟨⟨y,g⟩,f _ ⟨y,g⟩⟩
    · have h := reverse1114 (V i) (d+d+d) ⟨y,g⟩
      exact .inr ⟨h,f _ h⟩
    exact .inl ⟨⟨y,g⟩,f _ ⟨y,g⟩⟩
  apply (not_le_of_gt bound)
  rcases K.eq_empty_or_nonempty with emp|⟨i,m⟩
  · have l : 2*H.card ≤ n := half1130 H d fail
    rw [emp,card_empty];omega
  rcases options i m with ⟨_,q⟩|⟨_,q⟩
  · refine one1129 V A w ok K sub d _ nz4 (by rw [← mul_smul];exact kd) fail q ?_
    intro j p
    refine ((options j p).resolve_right (fun g => ?_)).1
    apply sumfree1109 many g.2 rare
    rwa [show d+d+d+d=4 • d by abel]
  refine both1129 V A w ok K sub d nz third (.inr kd) fail q ?_
  intro j p
  refine ((options j p).resolve_left (fun g => ?_)).1
  apply sumfree1109 many q rare
  rw [show d+d+d+d=4 • d by abel]; exact g.2
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma charge1131 (S H : Finset (Fin n)) (d e y : Fin n) (gap : line36 e S)
    (room : y ∈ H) (both : y+e ∈ H) (b : blocked S H d) :
    cost S H d ≤ cost S {y,y+e} d := by
  obtain ⟨u,h⟩ := translate1117 S {y,y+e} e gap ⟨y,rfl⟩
  have move (x) (m : x ∈ S) : x+ -u ∈ ({y,y+e} : Finset (Fin n)) := by
    rwa [← h,shift_mem,neg_add_cancel_right]
  have free (x) (m : x ∈ S) : x+ -u ∈ H := by
    rcases mem_insert.mp (move x m) with l|l
    · rwa [l]
    rwa [mem_singleton.mp l]
  have sub (a) (ha : -a=d ∨ -a= -d) : hit S H a ⊆ hit S {y,y+e} a := by
    intro x m
    obtain ⟨p,r⟩ := mem_filter.mp m
    obtain ⟨z,l,q⟩ := b _ free _ ha x p (by rwa [sub_neg_eq_add])
    rw [sub_neg_eq_add] at q
    exact mem_filter.mpr ⟨p,q ▸ move z l⟩
  exact Nat.add_le_add (card_le_card (sub _ (.inr rfl))) (card_le_card (sub _ (.inl (neg_neg d))))
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma sixGap1132 (d e : Fin n) (third : d+d+d ≠ 0) (nz : 4 • d ≠ 0)
    (kd : 6 • d=0) (ke : 6 • e=0) (act : e+e+e ≠ 0) :
    e=d ∨ e= -d ∨ e=d+d+d := by
  have c := unique1040 _ _ act third (by rwa [show 2 • (e+e+e)=6 • e by abel])
    (by rwa [show 2 • (d+d+d)=6 • d by abel])
  let a := d+d
  have h : 3 • a=0 := by rwa [show 3 • a=6 • d by unfold a;abel]
  have k : a+a ≠ 0 := by rwa [show a+a=4 • d by unfold a;abel]
  have l : a ≠ 0 := fun p => k (by simp [p])
  have r : a ≠ -a := fun p => k (add_eq_zero_iff_eq_neg.mpr p)
  have eq : ({0,a,-a} : Finset (Fin n))=kernel974 n 3 := by
    refine eq_of_subset_of_card_le ?_ ((small974 3 (by decide)).trans ?_)
    · simp [kernel974,insert_subset_iff,h]
    simp [l,l.symm,r]
  have p : e-d ∈ kernel974 n 3 := by
    simp [kernel974,show 3 • (e-d)=(e+e+e)-(d+d+d) by abel,c]
  rw [← eq,mem_insert,mem_insert,mem_singleton] at p
  rcases p with z|z|z
  · exact .inl (sub_eq_zero.mp z)
  · right;right;rw [sub_eq_iff_eq_add.mp z]
  right;left;rw [sub_eq_iff_eq_add.mp z];unfold a;abel
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma fourGap1133 (H : Finset (Fin n)) (d e : Fin n)
    (third : d+d+d ≠ 0) (kd : 6 • d=0) (ke : 4 • e=0) (ne : e ≠ 0)
    (many : n+6 < 3*H.card) (fail : ∀ x ∈ H, x+d ∉ H) (rare : scarce1108 H e) :
    e=d+d+d := by
  have h : 2 • (d+d+d)=0 := by rwa [show 2 • (d+d+d)=6 • d by abel]
  by_cases z : e+e=0
  · exact unique1040 _ _ ne third (by rwa [two_smul]) h
  have eq := unique1040 _ _ z third (by rwa [show 2 • (e+e)=4 • e by abel]) h
  have l : e+(d+d+d)= -e := by rw [← eq,← add_eq_zero_iff_eq_neg,show e+(e+e)+e=4 • e by abel,ke]
  let Y := H \ starts H e
  have no (x) (m : x ∈ Y) : x+e ∉ Y := fun p => (mem_sdiff.mp m).2
    (mem_filter.mpr ⟨(mem_sdiff.mp m).1,(mem_sdiff.mp p).1⟩)
  have b := third900 Y d e (d+d+d) (by rwa [two_smul] at h) rfl
    (fun x m p => fail x (mem_sdiff.mp m).1 (mem_sdiff.mp p).1) no
    (by intro x m p;apply no _ p; rwa [l,neg_add_cancel_right])
  rw [Fintype.card_fin] at b
  have c : Y.card+(starts H e).card=H.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  unfold scarce1108 at rare
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma eightGap1134 (a : Fin n) (nz : 4 • a ≠ 0) (k : 8 • a=0)
    (S : Finset (Fin n)) (size : S.card=2) (rk : rank1093 S=1) :
    line36 a S ∨ line36 (a+a+a) S := by
  obtain ⟨y,e,h,ne⟩ := pair1092 S size
  have b := (stride1093 _ _ _ h 8).mp (period1130 _ rk.le)
  have no : 4 • e ≠ 0 := by
    intro g
    rw [rank1093,if_pos ((stride1093 _ _ _ h 4).mpr g)] at rk
    omega
  rcases options1128 a e nz k ne b with r|r|r|r|r|r|r
  · exact .inl ⟨y,by rwa [r] at h⟩
  · exact .inl (reverse1114 _ _ ⟨y,by rwa [r] at h⟩)
  · exact (no (by rwa [r,show 4 • (a+a)=8 • a by abel])).elim
  · exact (no (by rw [r,smul_neg,show 4 • (a+a)=8 • a by abel,k,neg_zero])).elim
  · exact .inr ⟨y,by rwa [r] at h⟩
  · exact .inr (reverse1114 _ _ ⟨y,by rwa [r] at h⟩)
  exact (no (by rw [r,show 4 • (4 • a)=2 • (8 • a) by abel,k,smul_zero])).elim

lemma split1134 (H : Finset (Fin n)) (d a : Fin n) (nz : 4 • a ≠ 0) (k : 8 • a=0)
    (third : d+d+d ≠ 0) (kd : 6 • d=0) (many : n+6 < 3*H.card) (fail : ∀ x ∈ H, x+d ∉ H) :
    ∃ e f y, y ∈ H ∧ y+e ∈ H ∧ ∀ S : Finset (Fin n), S.card=2 → rank1093 S=1 →
      line36 e S ∨ line36 f S := by
  have h : 2 • (d+d+d)=0 := by rwa [show 2 • (d+d+d)=6 • d by abel]
  have p := unique1040 _ _ nz third (by rw [← mul_smul];exact k) h
  by_cases z : ∃ y ∈ H, y+a ∈ H
  · obtain ⟨y,m,r⟩ := z
    exact ⟨a,_,y,m,r,eightGap1134 a nz k⟩
  push Not at z
  by_cases t : ∃ y ∈ H, y+(a+a+a) ∈ H
  · obtain ⟨y,m,r⟩ := t
    exact ⟨_,a,y,m,r,fun S u v => (eightGap1134 a nz k S u v).symm⟩
  push Not at t
  have b := third900 H d a (d+d+d) (by rwa [two_smul] at h) rfl fail z
    (by intro x m g;apply t _ g;rw [← p,show x+(a+4 • a)+(a+a+a)=x+8 • a by abel,k,add_zero];exact m)
  rw [Fintype.card_fin] at b
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma groups1135 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (third : d+d+d ≠ 0) (kd : 6 • d=0) (no : ¬∃ g, placed V (insert t A) g) :
    let H := (used981 V A w)ᶜ
    let R := fun i => shift (V i) (w i)
    ∃ G F : Finset (Fin n), F.card ≤ 2 ∧ ((G.card=0 ∧ F.card=0) ∨ 2*n+6*(waiting1094 V A).card+G.card ≤
      (∑ j, wt944 (V j).card)+(∑ j, extra953 (V j).card)+3) ∧
      ∀ i ∈ A, (V i).card=2 → rank1093 (V i)=1 → 0 < cost (R i) H d →
      i ∈ G ∨ cost (R i) H d ≤ cost (R i) F d := by
  classical
  intro H R
  by_cases some : ∃ i ∈ A, (V i).card=2 ∧ rank1093 (V i)=1 ∧ 0 < cost (R i) H d
  case neg =>
    exact ⟨∅,∅,by simp,.inl ⟨rfl,rfl⟩,fun i m s k h => (some ⟨i,m,s,k,h⟩).elim⟩
  obtain ⟨j,jm,size,rk,jt⟩ := some
  obtain ⟨u,a,g,_⟩ := pair1092 _ size
  have nz : 4 • a ≠ 0 := by
    intro b
    rw [rank1093,if_pos ((stride1093 _ _ _ g 4).mpr b)] at rk
    omega
  have k := (stride1093 _ _ _ g 8).mp (period1130 _ rk.le)
  have stuck := stuck981 V A w ok t no
  have fail := edge1086 _ _ _ _ line stuck.1
  obtain ⟨e,f,y,m,r,split8⟩ := split1134 H d a nz k third kd
    (spread1109 V budget A t stage w ok x d line no).1 fail
  let F : Finset (Fin n) := {y,y+e}
  have small : F.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have pay (i) (p : i ∈ A) (l : line36 e (V i)) : cost (R i) H d ≤ cost (R i) F d :=
    charge1131 (R i) H d e y (copy1105 _ e l (w i)) m r
      (block1086 _ _ _ x d line (stuck.2 i p) (fun _ z => mem_biUnion.mpr ⟨i,p,z⟩))
  by_cases active : ∃ i ∈ A, (V i).card=2 ∧ rank1093 (V i)=1 ∧ 0 < cost (R i) H d ∧ line36 f (V i)
  · obtain ⟨i,p,s,h,touch,v,b⟩ := active
    have z := frequency1106 V budget A t stage w ok x d line no i p s touch v f b (by omega)
    simp only [h,show orbitWidth1093 1=4 by rfl,fun j => (scale1094 j).2,sum_add_distrib] at z
    refine ⟨copies1105 V A f,F,small,.inr z,?_⟩
    intro l ml sl hl _
    exact (split8 _ sl hl).symm.imp (fun g => mem_filter.mpr ⟨ml,g⟩) (pay l ml)
  have z := frequency1106 V budget A t stage w ok x d line no j jm size jt u a g (by omega)
  simp only [rk,show orbitWidth1093 1=4 by rfl,fun j => (scale1094 j).2,sum_add_distrib] at z
  refine ⟨copies1105 V A a,F,small,.inr z,?_⟩
  intro i p s h touch
  exact .inr (pay i p ((split8 _ s h).resolve_right (fun g => active ⟨i,p,s,h,touch,g⟩)))
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma hitTotal1136 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (F : Finset (Fin n)) (d : Fin n) :
    (∑ i ∈ A, (hit (shift (V i) (w i)) F d).card) =
      (used981 V A w ∩ shift F d).card := by
  let f := fun i => hit (shift (V i) (w i)) F d
  have dis : Set.PairwiseDisjoint (A : Set (Fin n)) f :=
    fun i m j p e => (ok i m j p e).mono (filter_subset _ _) (filter_subset _ _)
  have eq : A.biUnion f=used981 V A w ∩ shift F d := by
    ext x
    simp only [f,hit,used981,mem_biUnion,mem_filter,mem_inter,shift_mem]
    grind
  rw [← eq,card_biUnion dis]

lemma total1136 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (F : Finset (Fin n)) (d : Fin n)
    (fail : ∀ x ∈ (used981 V A w)ᶜ, x+d ∉ (used981 V A w)ᶜ) :
    (∑ i ∈ A, cost (shift (V i) (w i)) F d) ≤ 2*F.card ∧
    (∑ i ∈ A, cost (shift (V i) (w i)) (used981 V A w)ᶜ d) = 2*(used981 V A w)ᶜ.card := by
  let U := used981 V A w
  have sub (e) (g : e=d ∨ e= -d) : shift Uᶜ e ⊆ U := by
    intro x m
    by_contra l
    have s := (shift_mem _ _ _).mp m
    rcases g with rfl|rfl
    · exact fail x (mem_compl.mpr l) s
    exact fail _ s (by rw [neg_add_cancel_right];exact mem_compl.mpr l)
  simp only [cost,sum_add_distrib,hitTotal1136 V A w ok,two_mul]
  constructor
  · exact Nat.add_le_add ((card_le_card inter_subset_right).trans (shift_size F d).le)
      ((card_le_card inter_subset_right).trans (shift_size F (-d)).le)
  rw [inter_eq_right.mpr (sub d (.inl rfl)),inter_eq_right.mpr (sub (-d) (.inr rfl)),shift_size,shift_size]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma pay1137 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (d : Fin n)
    (ex : excess1095 V A t w d) (rk : rank1093 (V t)=2)
    (G F : Finset (Fin n)) (small : F.card ≤ 2) (freq : ((G.card=0 ∧ F.card=0) ∨ 2*n+6*(waiting1094 V A).card+G.card ≤
      (∑ j, wt944 (V j).card)+(∑ j, extra953 (V j).card)+3)) :
    let B := ∑ i, big953 (V i).card
    let H := (used981 V A w)ᶜ
    let s := shortfall1094 V A w d
    n+s+2*G.card+2*F.card+4 < 2*(H.card+(rows1122 V A).card) ∧
    2*B+s+4*G.card+2*F.card < 2*H.card := by
  let B := ∑ i, big953 (V i).card
  let p := ∑ i, pair953 (V i).card
  let Q := rows1122 V A
  have mass : (used981 V A w).card ≤ B+2*Q.card := by
    unfold used981
    rw [used_size V A w ok]
    have eq (i) (m : i ∈ A) : (V i).card=big953 (V i).card + 2*pair953 (V i).card := by
      have := stage.1 i m
      unfold big953 pair953
      split_ifs <;> omega
    rw [sum_congr rfl eq,sum_add_distrib,← mul_sum]
    have c : Q.card=∑ i ∈ A, pair953 (V i).card := by rw [show Q=rows1122 V A from rfl,rows1122,card_filter];rfl
    rw [c]
    exact Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ A)) _
  have top : 10*B + 11*p + 10*(∑ i, wt944 (V i).card) + 10*(∑ i, middle953 (V i).card) < 25*n :=
    budget.2.2.2.2.1
  have low : 0 < (waiting1094 V A).card := card_pos.mpr
    ⟨t,mem_filter.mpr ⟨mem_univ _,stage.2.2.2.1,stage.2.2.1⟩⟩
  have eq : Q.card+(waiting1094 V A).card=p := count1122 V A
  have lim : 2*B+2*p+3*(∑ i, wt944 (V i).card)+(∑ i, middle953 (V i).card)+2*(∑ i, extra953 (V i).card)<7*n :=
    budget.2.2.2.2.2.1
  have low2 : 2*(B+p)<n := budget.2.1
  simp only [excess1095,rk,show orbitWidth1093 2=3 by rfl,fun j => (scale1094 j).1,sum_add_distrib] at ex
  have z : 2*B+2*Q.card+shortfall1094 V A w d+2*G.card+2*F.card+4 < n := by
    rcases freq with l|l <;> omega
  unfold Q at z mass
  simp only [card_compl,Fintype.card_fin]
  unfold B at *
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma both1138 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (K : Finset (Fin n)) (sub : K ⊆ rows1122 V A)
    (d : Fin n) (nz : d ≠ 0) (third : d+d+d ≠ 0) (per : 6 • d=0 ∨ 8 • d=0)
    (fail : ∀ x ∈ (used981 V A w)ᶜ, x+d ∉ (used981 V A w)ᶜ)
    (rare : scarce1108 (used981 V A w)ᶜ (d+d+d))
    (only : ∀ i ∈ K, line36 d (V i) ∨ line36 (d+d+d) (V i)) :
    2*((used981 V A w)ᶜ.card+K.card) ≤ n+4 := by
  have cl : closed903 (colors910 d) := closed910 (by
    rw [show d+d+d+(d+d+d)=6 • d by abel,show d+d+d+d+(d+d+d+d)=8 • d by abel]; exact per)
  have zero : 0 ∉ colors910 d := by simp only [colors910,mem_insert,mem_singleton,eq_neg_iff_add_eq_zero,zero_add];tauto
  exact bad1129 V A w ok K sub _ d (by simp [colors910]) (neg910 d) cl zero
    (by
      intro i m
      rcases only i m with a|a
      · exact ⟨d,by simp [colors910],a⟩
      exact ⟨d+d+d,by simp [colors910],a⟩) d _ fail rare
    (by intro u m;simpa [colors910] using m)

theorem types1138 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (third : d+d+d ≠ 0) (rk : rank1093 (V t)=2)
    (no : ¬∃ g, placed V (insert t A) g) :
    let H := (used981 V A w)ᶜ
    let R := fun i => shift (V i) (w i)
    6 • d=0 ∧ ∃ G F : Finset (Fin n), F.card ≤ 2 ∧ ((G.card=0 ∧ F.card=0) ∨ 2*n+6*(waiting1094 V A).card+G.card ≤
      (∑ j, wt944 (V j).card)+(∑ j, extra953 (V j).card)+3) ∧
      ∀ i ∈ rows1122 V A, 0 < cost (R i) H d →
      line36 d (V i) ∨ (line36 (d+d+d) (V i) ∧ scarce1108 H (d+d+d)) ∨
      i ∈ G ∨ cost (R i) H d ≤ cost (R i) F d := by
  intro H R
  have kd : 6 • d=0 := by
    apply (stride1093 _ _ _ line 6).mp
    unfold rank1093 at rk
    split_ifs at rk <;> first | assumption | omega
  have nz : 4 • d ≠ 0 := by
    intro g
    rw [rank1093,if_pos ((stride1093 _ _ _ line 4).mpr g)] at rk
    omega
  obtain ⟨G,F,small,freq,group⟩ := groups1135 V budget A t stage w ok x d line third kd no
  refine ⟨kd,G,F,small,freq,?_⟩
  intro i p touch
  obtain ⟨m,size⟩ := mem_filter.mp p
  have key := (stage.2.2.2.2.2 i m size).trans rk.le
  by_cases k : rank1093 (V i)=1
  · exact .inr (.inr (group i m size k touch))
  obtain ⟨y,e,g,ne⟩ := pair1092 _ size
  have fail := edge1086 _ _ _ _ line (stuck981 V A w ok t no).1
  obtain ⟨many,_,spread⟩ := spread1109 V budget A t stage w ok x d line no
  have pick (l : e=d+d+d) : line36 (d+d+d) (V i) ∧ scarce1108 H (d+d+d) := by
    rw [← l];exact ⟨⟨y,g⟩,spread i m size touch _ ⟨y,g⟩⟩
  by_cases u : rigid975 (V i) 4
  · exact .inr (.inl (pick (fourGap1133 H d e third kd ((stride1093 _ _ _ g 4).mp u) ne
      many fail (spread i m size touch _ ⟨y,g⟩))))
  have v : rigid975 (V i) 6 := by
    rw [rank1093,if_neg u] at k key
    by_cases b : rigid975 (V i) 8
    · exact (k (if_pos b)).elim
    by_contra c
    rw [if_neg b,if_neg c] at key
    omega
  have a := (active1113 V budget A t stage w ok x d line no i m size touch y e g).1
  rcases sixGap1132 d e third nz kd ((stride1093 _ _ _ g 6).mp v) a with l|l|l
  · exact .inl ⟨y,by rwa [l] at g⟩
  · exact .inl (reverse1114 _ _ ⟨y,by rwa [l] at g⟩)
  exact .inr (.inl (pick l))
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem six1139 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (nz : d ≠ 0) (third : d+d+d ≠ 0)
    (ex : excess1095 V A t w d) (rk : rank1093 (V t)=2) :
    ∃ g, placed V (insert t A) g := by
  classical
  by_contra no
  let R := fun i => shift (V i) (w i)
  let H := (used981 V A w)ᶜ
  let Q := rows1122 V A
  obtain ⟨kd,G,F,small,freq,types⟩ := types1138 V budget A t stage w ok x d line third rk no
  obtain ⟨low,high⟩ := pay1137 V budget A t stage w ok d ex rk G F small freq
  have fail := edge1086 _ _ _ _ line (stuck981 V A w ok t no).1
  obtain ⟨limit,total⟩ := total1136 V A w ok F d fail
  have bound (J : Finset (Fin n)) (sub : J ⊆ A) (k : ℕ) :
      (∑ i ∈ J, (deficit1087 H d (R i)+(if i ∈ G then k else 0)+cost (R i) F d)) ≤
      shortfall1094 V A w d+k*G.card+2*F.card := by
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm _ k]
    exact Nat.add_le_add (Nat.add_le_add (sum_le_sum_of_subset sub)
      (Nat.mul_le_mul_left _ (card_le_card (show J.filter (· ∈ G) ⊆ G from fun i m => (mem_filter.mp m).2))))
      ((sum_le_sum_of_subset sub).trans limit)
  by_cases rare : scarce1108 H (d+d+d)
  · let K := Q.filter fun i => line36 d (V i) ∨ line36 (d+d+d) (V i)
    have sub : K ⊆ Q := filter_subset _ _
    have cap := both1138 V A w ok K sub d nz third (.inl kd) fail rare (fun _ m => (mem_filter.mp m).2)
    have point (i) (p : i ∈ Q \ K) :
        2 ≤ deficit1087 H d (R i)+(if i ∈ G then 2 else 0)+cost (R i) F d := by
      obtain ⟨m,l⟩ := mem_sdiff.mp p
      have size : (R i).card=2 := (shift_size _ _).trans (mem_filter.mp m).2
      rw [deficit1087,if_pos size]
      by_cases g : i ∈ G
      · rw [if_pos g];omega
      rw [if_neg g]
      by_cases z : 0 < cost (R i) H d
      · rcases types i m z with h|h|h|h
        · exact (l (mem_filter.mpr ⟨m,.inl h⟩)).elim
        · exact (l (mem_filter.mpr ⟨m,.inr h.1⟩)).elim
        · contradiction
        change cost (R i) H d ≤ cost (R i) F d at h
        omega
      omega
    have pay := (sum_le_sum point).trans (bound _ (sdiff_subset.trans (filter_subset _ _)) 2)
    rw [sum_const,smul_eq_mul] at pay
    have eq := card_sdiff_add_card_eq_card sub
    unfold Q at pay eq
    omega
  have point (i) (p : i ∈ A) :
      cost (R i) H d ≤ 2*big953 (V i).card+
        (deficit1087 H d (R i)+(if i ∈ G then 4 else 0)+cost (R i) F d) := by
    have upper : cost (R i) H d ≤ (V i).card+(V i).card := by
      unfold cost R
      exact Nat.add_le_add ((hit_le _ _ _).trans (shift_size _ _).le) ((hit_le _ _ _).trans (shift_size _ _).le)
    by_cases b : 3 ≤ (V i).card
    · rw [big953,if_pos b];omega
    have size : (V i).card=2 := by have := stage.1 i p;omega
    have m : i ∈ Q := mem_filter.mpr ⟨p,size⟩
    by_cases z : 0 < cost (R i) H d
    · rcases types i m z with h|h|h|h
      · have a : ¬2 ≤ cost (R i) H d := fun u =>
          high1127 V A t w ok x d line third no i (mem_filter.mpr ⟨m,u⟩) h
        rw [deficit1087,if_pos (show (R i).card=2 from (shift_size _ _).trans size)]
        omega
      · exact (rare h.2).elim
      · rw [if_pos h];omega
      change cost (R i) H d ≤ cost (R i) F d at h
      omega
    omega
  have pay := sum_le_sum point
  rw [sum_add_distrib,← mul_sum] at pay
  have b : (∑ i ∈ A, big953 (V i).card) ≤ ∑ i, big953 (V i).card := sum_le_sum_of_subset (subset_univ A)
  have c := bound A (Subset.refl _) 4
  change (∑ i ∈ A, cost (R i) H d) = 2*(used981 V A w)ᶜ.card at total
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def mixed1140 (n : ℕ) [NeZero n] :=
  ∀ (V : Fin n → Finset (Fin n)), (∑ i, (V i).card)=n →
    budget953 (fun i => (V i).card) → 2*n+3 < (∑ i, wt1087 3 (V i).card) →
    ∀ (A : Finset (Fin n)) (t : Fin n) (w : Fin n → Fin n) (x d : Fin n),
    stage1095 V A t → placed V A w → V t={x,x+d} → d ≠ 0 →
    d+d+d ≠ 0 → excess1095 V A t w d →
    rank1093 (V t)=3 → 3*(∑ i, pair953 (V i).card) < 25*(exceptional1123 V A w d).card →
    ∃ g, placed V (insert t A) g

lemma finish1140 (even : n%2=0 → mixed1140 n) : horizontal955 n := by
  by_cases h : n%2=0
  swap
  · exact oddHorizontal1124 h
  apply horiz1097
  intro V size budget high A t w x d stage ok line nz third ex
  by_contra no
  have ord : rank1093 (V t)=3 := by
    have pos := stage.2.2.2.2.1
    have one : rank1093 (V t) ≠ 1 := fun k => no (eight1130 V budget A t stage w ok x d line nz third ex k)
    have two : rank1093 (V t) ≠ 2 := fun k => no (six1139 V budget A t stage w ok x d line nz third ex k)
    unfold rank1093 at *
    split_ifs at * <;> omega
  refine no (even h V size budget high A t w x d stage ok line nz third ex ord ?_)
  exact lt_of_not_ge (fun l => no (solve1123 V budget A t stage w ok x d line ex ord l))
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem must911 (H : Finset G) (s t q a b : G)
    (half : q+q=0) (three : s+s+s = q)
    (hs : ∀ x ∈ H, x+s ∈ H → x=a ∨ x+s=a)
    (ht : ∀ x ∈ H, x+t ∈ H → x=b ∨ x+t=b)
    (large : Fintype.card G+6 < 3*H.card) :
    ∃ x ∈ H, x+(t+q) ∈ H ∧ x ≠ a ∧ x ≠ b ∧ x+(t+q) ≠ a ∧ x+(t+q) ≠ b := by
  let V := H \ {a,b}
  have drop : H.card ≤ V.card+2 := by
    have h := card_le_card (show H ⊆ V ∪ {a,b} from by
      intro x hx
      by_cases h : x ∈ ({a,b} : Finset G)
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))
    have u := card_union_le V {a,b}
    have v := card_insert_le a ({b} : Finset G)
    rw [card_singleton] at v
    omega
  have sm (x : G) : x ∈ V ↔ x ∈ H ∧ x ≠ a ∧ x ≠ b := by simp [V]
  have e : ∃ x ∈ V, x+(t+q) ∈ V := by
    by_contra! h
    have l := third900 V s t q half three (by
      intro x hx hy
      rw [sm] at hx hy
      exact (hs x hx.1 hy.1).elim hx.2.1 hy.2.1) (by
      intro x hx hy
      rw [sm] at hx hy
      exact (ht x hx.1 hy.1).elim hx.2.2 hy.2.2) h
    omega
  obtain ⟨x,hx,hy⟩ := e
  rw [sm] at hx hy
  exact ⟨x,hx.1,hy.1,hx.2.1,hx.2.2,hy.2⟩

theorem clash911 (H : Finset G) (s t q a b : G)
    (half : q+q=0) (three : s+s+s = q) (two : t+t=q)
    (hs : ∀ x ∈ H, x+s ∈ H → x=a ∨ x+s=a)
    (ht : ∀ x ∈ H, x+t ∈ H → x=b ∨ x+t=b)
    (large : Fintype.card G+6 < 3*H.card) : False := by
  obtain ⟨x,hx,hy,_,xb,_,yb⟩ := must911 H s t q a b half three hs ht large
  have h : x+(t+q)+t=x := by
    rw [add_assoc x,add_right_comm t q t,two,half,add_zero]
  have k := ht _ hy (by rwa [h])
  rw [h] at k
  exact k.elim yb xb
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma center1146 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (miss : t ∉ A) (st : (V t).card=2)
    (x d : Fin n) (line : V t={x,x+d})
    (no : ¬∃ g, placed V (insert t A) g)
    (i : Fin n) (m : i ∈ A) (two : (V i).card=2)
    (touch : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d)
    (y e : Fin n) (gap : V i={y,y+e}) : ∃ a, ∀ b ∈ (used981 V A w)ᶜ, b+e ∈ (used981 V A w)ᶜ → b=a ∨ b+e=a := by
  let U := used981 V A w
  let B := replace1102 A t i
  obtain ⟨v,p,_,z,sub⟩ := exchange1102 V A t w ok miss x d line i m two touch
  let W := used981 V B v
  have fail : ¬∃ g, placed V (insert i B) g := by
    unfold B replace1102
    rwa [insert_comm,insert_erase m]
  have eq : U.card=W.card := by
    unfold U W used981
    rw [used_size V A w ok,used_size V B v p]
    unfold B replace1102
    rw [sum_insert (fun h => miss (mem_of_mem_erase h)),← add_sum_erase A _ m,st,two]
  have low : (Wᶜ \ Uᶜ).card ≤ 1 := by
    apply le_trans (card_le_card (show Wᶜ \ Uᶜ ⊆ {z} from fun _ a =>
      mem_singleton.mpr ((mem_insert.mp (sub (mem_sdiff.mp a).1)).resolve_right (mem_sdiff.mp a).2))) (card_singleton _).le
  have l : (Uᶜ \ Wᶜ).card ≤ 1 := by
    rw [card_sdiff_comm (show Uᶜ.card=Wᶜ.card by rw [card_compl,card_compl,eq])]
    exact low
  obtain ⟨h,bound⟩ := card_le_one_iff_subset_singleton.mp l
  have keep (u) (m' : u ∈ Uᶜ) (ne : u ≠ h) : u ∈ Wᶜ := by
    by_contra g
    exact ne (mem_singleton.mp (bound (mem_sdiff.mpr ⟨m',g⟩)))
  refine ⟨h,?_⟩
  intro u b c
  by_contra! h
  exact edge1086 _ _ _ _ gap (stuck981 V B v p i fail).1 u (keep u b h.1) (keep _ c h.2)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

structure data1147 (V : Fin n → Finset (Fin n)) (E H : Finset (Fin n)) (L U I : ℕ) : Prop where
  many : n+6 < 3*H.card
  idle : 2*I ≤ L
  size : ∀ i ∈ E, (V i).card=2
  rank : ∀ i ∈ E, rank1093 (V i) ≠ 3
  third : ∀ i ∈ E, ∀ e, line36 e (V i) → e+e+e ≠ 0
  rare : ∀ i ∈ E, ∀ e, line36 e (V i) → scarce1108 H e
  center : ∀ i ∈ E, ∀ e, line36 e (V i) → ∃ a, ∀ b ∈ H, b+e ∈ H → b=a ∨ b+e=a
  eight : ∀ J ⊆ E, ∀ e, (∀ i ∈ J, rank1093 (V i)=1 ∧ line36 e (V i)) → J.card ≤ L+U+1
  edge : ∀ J ⊆ E, ∀ e, (∀ i ∈ J, line36 e (V i)) → ∀ y ∈ H, y+e ∈ H → 2*(J.card+I) ≤ L+4

theorem dataOf1147 (V : Fin n → Finset (Fin n)) (budget : budget953 (fun x => (V x).card))
    (A : Finset (Fin n)) (t : Fin n) (stage : stage1095 V A t) (w : Fin n → Fin n)
    (ok : placed V A w) (x d : Fin n) (line : V t={x,x+d})
    (ex : excess1095 V A t w d) (ordinary : rank1093 (V t)=3)
    (no : ¬∃ g, placed V (insert t A) g) (L U : ℕ)
    (price : L+6*(waiting1094 V A).card+2*n=(∑ j, wt944 (V j).card)+2)
    (extra : U=∑ j, extra953 (V j).card) :
    data1147 V (exceptional1123 V A w d) (used981 V A w)ᶜ L U (idle1101 V A w d).card := by
  classical
  let E := exceptional1123 V A w d
  let I := idle1101 V A w d
  let H := (used981 V A w)ᶜ
  let R := fun i => shift (V i) (w i)
  have short : shortfall1094 V A w d ≤ L := by
    simp only [excess1095,ordinary,show orbitWidth1093 3=5 from rfl,ordinary1088] at ex
    omega
  have info (i) (m : i ∈ E) := mem_filter.mp (mem_sdiff.mp (mem_filter.mp m).1).1
  have touch (i) (m : i ∈ E) : 0 < cost (R i) H d :=
    Nat.pos_of_ne_zero fun g => (mem_sdiff.mp (mem_filter.mp m).1).2
      (mem_filter.mpr ⟨(info i m).1,(info i m).2,g⟩)
  obtain ⟨many,_,rare⟩ := spread1109 V budget A t stage w ok x d line no
  refine ⟨many,(idleBound1101 V A w d).trans short,fun i m => (info i m).2,
    fun _ m => (mem_filter.mp m).2,?_,fun i m => rare i (info i m).1 (info i m).2 (touch i m),?_,?_,?_⟩
  · rintro i m e ⟨y,g⟩
    exact (active1113 V budget A t stage w ok x d line no i (info i m).1 (info i m).2 (touch i m) y e g).1
  · rintro i m e ⟨y,g⟩
    exact center1146 V A t w ok stage.2.2.1 stage.2.2.2.1 x d line no i (info i m).1 (info i m).2 (touch i m) y e g
  · intro J sub e h
    rcases J.eq_empty_or_nonempty with z|⟨i,m⟩
    · simp [z]
    obtain ⟨rk,y,g⟩ := h i m
    have l := frequency1106 V budget A t stage w ok x d line no i (info i (sub m)).1 (info i (sub m)).2
      (touch i (sub m)) y e g (by omega)
    simp only [rk,show orbitWidth1093 1=4 by rfl,fun j => (scale1094 j).2,sum_add_distrib] at l
    exact (card_le_card (show J ⊆ copies1105 V A e from fun j p =>
      mem_filter.mpr ⟨(info j (sub p)).1,(h j p).2⟩)).trans (by omega)
  intro J sub e g y m r
  let F : Finset (Fin n) := {y,y+e}
  have small : F.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have stuck := stuck981 V A w ok t no
  have limit := (total1136 V A w ok F d (edge1086 _ _ _ _ line stuck.1)).1
  have cap : J ∪ I ⊆ A := union_subset (fun j p => (info j (sub p)).1) (filter_subset _ _)
  have dis : Disjoint J I := disjoint_left.mpr fun _ p => (mem_sdiff.mp (mem_filter.mp (sub p)).1).2
  have b (i) (l : i ∈ J ∪ I) : 2 ≤ deficit1087 H d (R i)+cost (R i) F d := by
    rcases mem_union.mp l with p|p
    · obtain ⟨a,two⟩ := info i (sub p)
      have c : cost (R i) H d ≤ cost (R i) F d :=
        charge1131 (R i) H d e y (copy1105 _ e (g i p) (w i)) m r
          (block1086 _ _ _ x d line (stuck.2 i a) (fun _ z => mem_biUnion.mpr ⟨i,a,z⟩))
      rw [deficit1087,if_pos (show (R i).card=2 from (shift_size _ _).trans two)]
      omega
    obtain ⟨_,two,h⟩ := mem_filter.mp p
    change cost (R i) H d=0 at h
    rw [deficit1087,if_pos (show (R i).card=2 from (shift_size _ _).trans two),h]
    omega
  have l := (sum_le_sum b).trans (sum_le_sum_of_subset cap)
  rw [sum_const,smul_eq_mul,card_union_of_disjoint dis,sum_add_distrib] at l
  have z := l.trans (Nat.add_le_add short limit)
  change 2*(J.card+I.card) ≤ _
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def uniform1148 (V : Fin n → Finset (Fin n)) (X : Finset (Fin n)) :=
  ∃ e, ∀ i ∈ X, line36 e (V i)

def picks1148 (V : Fin n → Finset (Fin n)) (E : Finset (Fin n)) (L U I : ℕ) :=
  (∃ X ⊆ E, X.Nonempty ∧ uniform1148 V X ∧ ∃ f : ℕ, X.card+f=E.card+I ∧
    2*f ≤ 2*X.card+L+4 ∧ 2*f ≤ 2*U+3*L+6) ∨
  (∃ X Y : Finset (Fin n), X ∪ Y ⊆ E ∧ Disjoint X Y ∧ Y.Nonempty ∧ Y.card ≤ X.card ∧
    (∃ g, 4 • g ≠ 0 ∧ 6 • g=0 ∧
      (((∀ i ∈ X, line36 g (V i)) ∧ ∀ i ∈ Y, line36 (g+g+g) (V i)) ∨
       ((∀ i ∈ Y, line36 g (V i)) ∧ ∀ i ∈ X, line36 (g+g+g) (V i)))) ∧
    ∃ f : ℕ, X.card+Y.card+f=E.card+I ∧ 2*f ≤ 2*(X.card+Y.card)+L ∧ 2*f ≤ 2*U+3*L+2)

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}

lemma select1148 (X Y : Finset (Fin n)) (a : X ⊆ E) (b : Y ⊆ E)
    (u : uniform1148 V X) (v : uniform1148 V Y) (pos : 0 < X.card+Y.card)
    (lim : Y.card ≤ L+U+1) (c : ℕ) (size : X.card+Y.card+c=E.card+I) (cheap : 2*c ≤ L+4) :
    picks1148 V E L U I := by
  left
  rcases le_total Y.card X.card with h|h
  · exact ⟨X,a,card_pos.mp (by omega),u,Y.card+c,by omega,by omega,by omega⟩
  exact ⟨Y,b,card_pos.mp (by omega),v,X.card+c,by omega,by omega,by omega⟩

lemma all1148 (data : data1147 V E H L U I) (pos : E.Nonempty) (u : uniform1148 V E) :
    picks1148 V E L U I := by
  have := data.idle
  exact .inl ⟨E,Subset.refl _,pos,u,I,rfl,by omega,by omega⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}
variable {P K : Finset (Fin n)}

lemma split1149 (data : data1147 V E H L U I) (sub : K ⊆ E)
    (rk : ∀ i ∈ K, rank1093 (V i)=1) (diff : ¬uniform1148 V K) :
    ∃ a : Fin n, 4 • a ≠ 0 ∧ 8 • a=0 ∧
      ∃ X Y : Finset (Fin n), X ⊆ K ∧ Y ⊆ K ∧ X.card+Y.card=K.card ∧ X.Nonempty ∧ Y.Nonempty ∧
      (∀ i ∈ X, line36 a (V i)) ∧ ∀ i ∈ Y, line36 (a+a+a) (V i) := by
  classical
  rcases K.eq_empty_or_nonempty with l|⟨j,m⟩
  · exact (diff ⟨0,by simp [l]⟩).elim
  obtain ⟨y,a,g,_⟩ := pair1092 _ (data.size j (sub m))
  have r := rk j m
  have nz : 4 • a ≠ 0 := by
    intro z
    rw [rank1093,if_pos ((stride1093 _ _ _ g 4).mpr z)] at r
    omega
  have k := (stride1093 _ _ _ g 8).mp (period1130 _ r.le)
  let X := K.filter fun i => line36 a (V i)
  have sx : X ⊆ K := filter_subset _ _
  have ny : (K \ X).Nonempty := by
    by_contra l
    exact diff ⟨a,fun i p => by
      by_contra h
      exact l ⟨i,mem_sdiff.mpr ⟨p,fun b => h (mem_filter.mp b).2⟩⟩⟩
  refine ⟨a,nz,k,X,K \ X,sx,sdiff_subset,by rw [add_comm,card_sdiff_add_card_eq_card sx],
    ⟨j,mem_filter.mpr ⟨m,y,g⟩⟩,ny,fun _ p => (mem_filter.mp p).2,?_⟩
  intro i p
  obtain ⟨l,h⟩ := mem_sdiff.mp p
  exact (eightGap1134 a nz k _ (data.size i (sub l)) (rk i l)).resolve_left
    (fun z => h (mem_filter.mpr ⟨l,z⟩))

lemma noHalf1149 (data : data1147 V E H L U I) (sub : K ⊆ E)
    (rk : ∀ i ∈ K, rank1093 (V i)=1) (diff : ¬uniform1148 V K)
    (q : Fin n) (nz : q ≠ 0) (half : 2 • q=0) : ¬scarce1108 H q := by
  obtain ⟨a,b,c,_,_,sx,sy,_,⟨i,m⟩,⟨j,p⟩,u,v⟩ := split1149 data sub rk diff
  have l := data.rare i (sub (sx m)) _ (u i m)
  have r := data.rare j (sub (sy p)) _ (v j p)
  rw [← unique1040 _ _ b nz (by rw [← mul_smul];exact c) half,show 4 • a=a+(a+a+a) by abel]
  exact sumfree1109 data.many l r
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}
variable {P K : Finset (Fin n)}

lemma gen1150 (S : Finset (Fin n)) (a : Fin n) (gap : line36 a S) (rk : rank1093 S=2) :
    4 • a ≠ 0 ∧ 6 • a=0 := by
  obtain ⟨y,g⟩ := gap
  constructor
  · intro l
    rw [rank1093,if_pos ((stride1093 _ _ _ g 4).mpr l)] at rk
    omega
  apply (stride1093 _ _ _ g 6).mp
  unfold rank1093 at rk
  split_ifs at rk <;> first | assumption | omega

lemma zero1150 (S : Finset (Fin n)) (a : Fin n) (gap : line36 a S) (rk : rank1093 S=0) :
    4 • a=0 := by
  obtain ⟨y,g⟩ := gap
  apply (stride1093 _ _ _ g 4).mp
  by_contra u
  rw [rank1093,if_neg u] at rk
  split_ifs at rk

lemma lone1150 (data : data1147 V E H L U I)
    (j : Fin n) (m : j ∈ E) (a : Fin n) (gap : line36 a (V j)) (ne : a+a ≠ 0) (k : 4 • a=0) :
    uniform1148 V E := by
  have rare := data.rare j m a gap
  have half : 2 • (a+a)=0 := by rwa [show 2 • (a+a)=4 • a by abel]
  have no := sumfree1109 data.many rare rare
  refine ⟨a,?_⟩
  intro i p
  obtain ⟨y,e,g,nz⟩ := pair1092 _ (data.size i p)
  have f := data.rare i p e ⟨y,g⟩
  have r := data.rank i p
  by_cases t : rank1093 (V i)=2
  · have c := (gen1150 _ _ ⟨y,g⟩ t).2
    have q := unique1040 _ _ (data.third i p e ⟨y,g⟩) ne
      (by rwa [show 2 • (e+e+e)=6 • e by abel]) half
    obtain ⟨u,b⟩ := data.center i p e ⟨y,g⟩
    obtain ⟨v,h⟩ := data.center j m a gap
    exact (clash911 H e a _ u v (by rwa [two_smul] at half) q rfl b h (by rw [Fintype.card_fin];exact data.many)).elim
  have small : rank1093 (V i) ≤ 1 := by unfold rank1093 at *;split_ifs at * <;> omega
  have c := (stride1093 _ _ _ g 8).mp (period1130 _ small)
  by_cases b : 4 • e=0
  · rcases four1128 e a ne b k with h|h|h|h
    · contradiction
    · exact (no (h ▸ f)).elim
    · exact ⟨y,by rwa [h] at g⟩
    exact reverse1114 _ _ ⟨y,by rwa [h] at g⟩
  exfalso
  have z := sumfree1109 data.many f f
  rcases four1128 (e+e) a ne (by rwa [show 4 • (e+e)=8 • e by abel]) k with h|h|h|h
  · exact b (by rw [show 4 • e=(e+e)+(e+e) by abel,h,zero_add])
  · exact b (by rw [show 4 • e=(e+e)+(e+e) by abel,h,show a+a+(a+a)=4 • a by abel,k])
  · exact z (by rwa [h])
  exact z (by rw [h];exact neg1109 rare)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}
variable {P K : Finset (Fin n)}

lemma choose1151 (data : data1147 V E H L U I)
    (sp : P ⊆ E) (sk : K ⊆ E) (count : P.card+K.card=E.card)
    (rk : ∀ i ∈ K, rank1093 (V i)=1)
    (pos : E.Nonempty) (up : uniform1148 V P) (uk : uniform1148 V K) :
    picks1148 V E L U I := by
  obtain ⟨e,g⟩ := uk
  exact select1148 P K sp sk up ⟨e,g⟩ (by rw [count];exact card_pos.mpr pos)
    (data.eight K sk e (fun i m => ⟨rk i m,g i m⟩)) I (by rw [count]) (by have := data.idle;omega)

lemma pure1151 (data : data1147 V E H L U I) (pos : E.Nonempty)
    (rk : ∀ i ∈ E, rank1093 (V i)=1) : picks1148 V E L U I := by
  by_cases u : uniform1148 V E
  · exact all1148 data pos u
  obtain ⟨a,_,_,X,Y,sx,sy,c,h,_,l,r⟩ := split1149 data (Subset.refl _) rk u
  exact select1148 X Y sx sy ⟨a,l⟩ ⟨_,r⟩ (by rw [c];exact card_pos.mpr pos)
    (data.eight Y sy _ (fun i m => ⟨rk i (sy m),r i m⟩)) I (by rw [c]) (by have := data.idle;omega)

lemma triple1151 (data : data1147 V E H L U I)
    (sp : P ⊆ E) (sk : K ⊆ E) (count : P.card+K.card=E.card)
    (rk : ∀ i ∈ K, rank1093 (V i)=1)
    (diff : ¬uniform1148 V K) (j : Fin n) (m : j ∈ P) (s : Fin n)
    (period : 6 • s=0) (same : ∀ i ∈ P, line36 s (V i)) :
    picks1148 V E L U I := by
  obtain ⟨a,nz,eight,X,Y,sx,sy,c,⟨i,p⟩,_,l,r⟩ := split1149 data sk rk diff
  have third := data.third j (sp m) _ (same j m)
  have half : 2 • (s+s+s)=0 := by rwa [show 2 • (s+s+s)=6 • s by abel]
  have eq := unique1040 _ _ nz third (by rw [← mul_smul];exact eight) half
  obtain ⟨u,h⟩ := data.center j (sp m) _ (same j m)
  obtain ⟨v,g⟩ := data.center i (sk (sx p)) _ (l i p)
  obtain ⟨y,b,q,_⟩ := must911 H s a _ u v (by rwa [two_smul] at half) rfl h g
    (by rw [Fintype.card_fin];exact data.many)
  have cost := data.edge Y (sy.trans sk) _ r _ q (by
    rw [← eq,show y+(a+4 • a)+(a+a+a)=y+8 • a by abel,eight,add_zero]
    exact b)
  exact select1148 P X sp (sx.trans sk) ⟨s,same⟩ ⟨a,l⟩
    (by have := card_pos.mpr (show X.Nonempty from ⟨i,p⟩);omega)
    (data.eight X (sx.trans sk) a (fun i t => ⟨rk i (sx t),l i t⟩)) (Y.card+I) (by omega) cost
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}
variable {P K : Finset (Fin n)}

lemma pair1152 (data : data1147 V E H L U I)
    (sp : P ⊆ E) (sk : K ⊆ E) (count : P.card+K.card=E.card)
    (rk : ∀ i ∈ K, rank1093 (V i)=1)
    (pos : E.Nonempty) (uk : uniform1148 V K) (s : Fin n)
    (nz : 4 • s ≠ 0) (period : 6 • s=0)
    (both : ∀ i ∈ P, line36 s (V i) ∨ line36 (s+s+s) (V i)) :
    picks1148 V E L U I := by
  classical
  by_cases up : uniform1148 V P
  · exact choose1151 data sp sk count rk pos up uk
  obtain ⟨e,g⟩ := uk
  have limit := data.eight K sk e (fun i m => ⟨rk i m,g i m⟩)
  have idle := data.idle
  by_cases h : P.card ≤ K.card
  · have l := card_pos.mpr pos
    exact .inl ⟨K,sk,card_pos.mp (by omega),⟨e,g⟩,P.card+I,by omega,by omega,by omega⟩
  let X := P.filter fun i => line36 s (V i)
  let Y := P \ X
  have sx : X ⊆ P := filter_subset _ _
  have sy : Y ⊆ P := sdiff_subset
  have x : ∀ i ∈ X, line36 s (V i) := fun _ p => (mem_filter.mp p).2
  have y : ∀ i ∈ Y, line36 (s+s+s) (V i) := by
    intro i p
    obtain ⟨a,b⟩ := mem_sdiff.mp p
    exact (both i a).resolve_left (fun l => b (mem_filter.mpr ⟨a,l⟩))
  have px : X.Nonempty := by
    by_contra l
    exact up ⟨_,fun i p => y i (mem_sdiff.mpr ⟨p,fun b => l ⟨i,b⟩⟩)⟩
  have py : Y.Nonempty := by
    by_contra l
    exact up ⟨s,fun i p => by
      by_contra b
      exact l ⟨i,mem_sdiff.mpr ⟨p,fun a => b (x i a)⟩⟩⟩
  have eq : Y.card+X.card=P.card := card_sdiff_add_card_eq_card sx
  have dis : Disjoint X Y := disjoint_left.mpr fun _ m p => (mem_sdiff.mp p).2 m
  right
  rcases le_total Y.card X.card with r|r
  · exact ⟨X,Y,(union_subset sx sy).trans sp,dis,py,r,⟨s,nz,period,.inl ⟨x,y⟩⟩,K.card+I,by omega,by omega,by omega⟩
  exact ⟨Y,X,(union_subset sy sx).trans sp,dis.symm,px,r,⟨s,nz,period,.inr ⟨x,y⟩⟩,K.card+I,by omega,by omega,by omega⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}
variable {P K : Finset (Fin n)}

theorem select1153 (data : data1147 V E H L U I) (pos : E.Nonempty) :
    picks1148 V E L U I := by
  classical
  by_cases u : uniform1148 V E
  · exact all1148 data pos u
  let K := E.filter fun i => rank1093 (V i)=1
  let P := E \ K
  have sk : K ⊆ E := filter_subset _ _
  have sp : P ⊆ E := sdiff_subset
  have count : P.card+K.card=E.card := card_sdiff_add_card_eq_card sk
  have rk : ∀ i ∈ K, rank1093 (V i)=1 := fun _ p => (mem_filter.mp p).2
  have cat (i) (p : i ∈ P) : rank1093 (V i)=0 ∨ rank1093 (V i)=2 := by
    have a := data.rank i (sp p)
    have b : rank1093 (V i) ≠ 1 := fun l => (mem_sdiff.mp p).2 (mem_filter.mpr ⟨sp p,l⟩)
    unfold rank1093 at *
    split_ifs at * <;> omega
  have half (i) (p : i ∈ P) (r : rank1093 (V i)=0) (e) (g : line36 e (V i)) : 2 • e=0 := by
    rw [two_smul]
    by_contra ne
    exact u (lone1150 data i (sp p) e g ne (zero1150 _ _ g r))
  rcases P.eq_empty_or_nonempty with emp|⟨j,m⟩
  · apply pure1151 data pos
    intro i p
    by_contra h
    have z : i ∈ P := mem_sdiff.mpr ⟨p,fun b => h (rk i b)⟩
    simp [emp] at z
  by_cases gen : ∃ i ∈ P, rank1093 (V i)=2
  · obtain ⟨l,p,r⟩ := gen
    obtain ⟨x,s,g,_⟩ := pair1092 _ (data.size l (sp p))
    obtain ⟨nz,k⟩ := gen1150 _ s ⟨x,g⟩ r
    have third := data.third l (sp p) s ⟨x,g⟩
    have h : 2 • (s+s+s)=0 := by rwa [show 2 • (s+s+s)=6 • s by abel]
    have both (i) (b : i ∈ P) : line36 s (V i) ∨ line36 (s+s+s) (V i) := by
      obtain ⟨y,e,f,ne⟩ := pair1092 _ (data.size i (sp b))
      rcases cat i b with t|t
      · have z := unique1040 _ _ ne third (half i b t e ⟨y,f⟩) h
        exact .inr ⟨y,by rwa [z] at f⟩
      rcases sixGap1132 s e third nz k (gen1150 _ e ⟨y,f⟩ t).2
        (data.third i (sp b) e ⟨y,f⟩) with z|z|z
      · exact .inl ⟨y,by rwa [z] at f⟩
      · exact .inl (reverse1114 _ _ ⟨y,by rwa [z] at f⟩)
      exact .inr ⟨y,by rwa [z] at f⟩
    by_cases uk : uniform1148 V K
    · exact pair1152 data sp sk count rk pos uk s nz k both
    exact triple1151 data sp sk count rk uk l p s k (fun i b => (both i b).resolve_right
      (fun z => noHalf1149 data sk rk uk _ third h (data.rare i (sp b) _ z)))
  have zero (i) (p : i ∈ P) := (cat i p).resolve_right (fun r => gen ⟨i,p,r⟩)
  obtain ⟨y,e,f,ne⟩ := pair1092 _ (data.size j (sp m))
  have h := half j m (zero j m) e ⟨y,f⟩
  have uk : uniform1148 V K := by
    by_contra b
    exact noHalf1149 data sk rk b _ ne h (data.rare j (sp m) e ⟨y,f⟩)
  refine choose1151 data sp sk count rk pos ⟨e,?_⟩ uk
  intro i p
  obtain ⟨z,a,b,t⟩ := pair1092 _ (data.size i (sp p))
  have eq := unique1040 _ _ t ne (half i p (zero i p) a ⟨z,b⟩) h
  exact ⟨z,by rwa [eq] at b⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ}

structure links1154 (T : Finset (Fin n)) (p : Fin n → Fin n) : Prop where
  mem : ∀ x ∈ T, p x ∈ T
  inv : ∀ x ∈ T, p (p x)=x
  ne : ∀ x ∈ T, p x ≠ x

inductive trail1154 (T : Finset (Fin n)) (p : Fin n → Fin n) (R : Fin n → Finset (Fin n)) :
    Fin n → Fin n → Finset (Fin n) → Prop
  | last (x y) (m : x ∈ T) (link : p x=y) : trail1154 T p R x y ∅
  | more {w y C} (x z i) (m : x ∈ T) (link : p x=z)
      (row : R i={z,w}) (apart : z ≠ w) (fresh : i ∉ C)
      (rest : trail1154 T p R w y C) : trail1154 T p R x y (insert i C)

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

lemma links1154.inj (h : links1154 T p) : Set.InjOn p (T : Set (Fin n)) :=
  fun x m y l g => by rw [← h.inv _ m,← h.inv _ l,g]

lemma cover1154 (h : links1154 T p) (tr : trail1154 T p R x y C)
    (u : Fin n) (m : u ∈ insert x (insert y (C.biUnion R))) :
    p u ∈ insert x (insert y (C.biUnion R)) := by
  induction tr generalizing u with
  | last x y a b =>
    subst y
    simp only [biUnion_empty,mem_insert,notMem_empty,or_false] at *
    rcases m with rfl|rfl <;> simp [h.inv _ a]
  | @more w y C x z i a b row _ _ _ ih =>
    subst z
    rw [biUnion_insert,row] at m ⊢
    have sub : insert w (insert y (C.biUnion R)) ⊆ insert x (insert y ({p x,w} ∪ C.biUnion R)) := by
      intro v g; simp only [mem_insert,mem_union,mem_singleton] at *;tauto
    by_cases q : u=x
    · simp [q]
    by_cases r : u=p x
    · simp [r,h.inv _ a]
    apply sub
    apply ih
    simp only [mem_insert,mem_union,mem_singleton] at m ⊢
    tauto
end Gap

open Finset
namespace Gap
variable {n : ℕ}

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

lemma notin1155 (dis : Set.PairwiseDisjoint (S : Set (Fin n)) R)
    (sub : C ⊆ S) (i : Fin n) (m : i ∈ S) (ne : i ∉ C)
    (z : Fin n) (p : z ∈ R i) : z ∉ C.biUnion R := by
  intro b
  obtain ⟨j,l,g⟩ := mem_biUnion.mp b
  exact disjoint_left.mp (dis m (sub l) (by rintro rfl;contradiction)) p g

lemma safe1155 (h : links1154 T p) (tr : trail1154 T p R x y C)
    (dis : Set.PairwiseDisjoint (S : Set (Fin n)) R) (sub : C ⊆ S) (free : y ∉ S.biUnion R) :
    x ≠ y ∧ x ∉ C.biUnion R := by
  cases tr with
  | last x y m g =>
    subst y
    exact ⟨(h.ne _ m).symm,by simp⟩
  | @more w y C x z i m g row diff fresh rest =>
    obtain ⟨a,b⟩ := insert_subset_iff.mp sub
    have l : z ∈ R i := by simp [row]
    have r : z ≠ y := fun e => free (mem_biUnion.mpr ⟨i,a,e ▸ l⟩)
    have away : x ∉ insert w (insert y (C.biUnion R)) := by
      intro q
      have f := cover1154 h rest _ q
      rw [g,mem_insert,mem_insert] at f
      exact notin1155 dis b i a fresh _ l ((f.resolve_left diff).resolve_left r)
    rw [biUnion_insert,row]
    have ne : x ≠ z := fun e => h.ne _ m (g.trans e.symm)
    simp only [mem_insert,mem_union,mem_singleton] at away ⊢
    tauto

lemma other1155 (R : Fin n → Finset (Fin n)) (S : Finset (Fin n))
    (size : ∀ i ∈ S, (R i).card=2) (dis : Set.PairwiseDisjoint (S : Set (Fin n)) R) :
    ∃ g : Fin n → Fin n, Set.InjOn g (S.biUnion R : Set (Fin n)) ∧
      ∀ x ∈ S.biUnion R, g x ≠ x ∧ ∃ i ∈ S, R i={g x,x} := by
  have pick (x) : ∃ z, x ∈ S.biUnion R → z ≠ x ∧ ∃ i ∈ S, R i={z,x} := by
    by_cases h : x ∈ S.biUnion R
    · obtain ⟨i,p,b⟩ := mem_biUnion.mp h
      obtain ⟨u,v,ne,e⟩ := card_eq_two.mp (size i p)
      rw [e,mem_insert,mem_singleton] at b
      rcases b with rfl|rfl
      · exact ⟨v,fun _ => ⟨ne.symm,i,p,by rw [e,pair_comm]⟩⟩
      exact ⟨u,fun _ => ⟨ne,i,p,e⟩⟩
    exact ⟨x,fun l => (h l).elim⟩
  choose g good using pick
  refine ⟨g,?_,good⟩
  intro x m y l b
  obtain ⟨_,i,a,u⟩ := good x m
  obtain ⟨ne,j,c,v⟩ := good y l
  have ij : i=j := by
    by_contra q
    exact disjoint_left.mp (dis a c q) (show g x ∈ R i by simp [u]) (by simp [v,b])
  subst j
  have s : y ∈ R i := by simp [v]
  rw [u,b,mem_insert,mem_singleton] at s
  exact (s.resolve_left ne.symm).symm
end Gap

open Finset
namespace Gap
variable {n : ℕ}

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

theorem route1156 (h : links1154 T p)
    (size : ∀ i ∈ S, (R i).card=2) (dis : Set.PairwiseDisjoint (S : Set (Fin n)) R)
    (hs : H ⊆ T) (clear : Disjoint H (S.biUnion R)) (inside : S.biUnion R ⊆ T)
    (k z : ℕ) (room : T.card+2*z ≤ 2*H.card+2*S.card) (short : S.card < (k+1)*z) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ C ⊆ S, C.card ≤ k ∧ trail1154 T p R x y C := by
  classical
  by_contra no
  let P := S.biUnion R
  let F (j : ℕ) := T.filter fun u => ∃ y ∈ H, ∃ C ⊆ S, C.card ≤ j ∧ trail1154 T p R u y C
  have count : P.card=S.card*2 := by
    unfold P
    rw [card_biUnion dis,sum_congr rfl (g:=fun _ => 2) size,sum_const,smul_eq_mul]
  have low (j) (l : j ≤ k) : (F j).card+H.card+P.card ≤ T.card+(P ∩ F j).card := by
    have d : Disjoint (F j) H := by
      refine disjoint_left.mpr fun x m p => ?_
      obtain ⟨_,y,q,C,a,b,g⟩ := mem_filter.mp m
      exact no ⟨x,p,y,q,C,a,b.trans l,g⟩
    have r := card_union_add_card_inter P (F j)
    have c := card_le_card (union_subset (union_subset inside (show F j ⊆ T from filter_subset _ _)) hs)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨clear.symm,d⟩)] at c
    change (P ∪ F j).card+H.card ≤ _ at c
    omega
  have last (j) (y) (m : y ∈ H) : p y ∈ F j :=
    mem_filter.mpr ⟨h.mem _ (hs m),y,m,∅,empty_subset _,by simp,.last _ _ (h.mem _ (hs m)) (h.inv _ (hs m))⟩
  obtain ⟨g,inj,other⟩ := other1155 R S size dis
  have step (j : ℕ) : H.card+(P ∩ F j).card ≤ (F (j+1)).card := by
    let B := P ∩ F j
    have pair (x) (m : x ∈ B) : g x ∈ P ∧ p (g x) ∈ F (j+1) := by
      obtain ⟨a,b⟩ := mem_inter.mp m
      obtain ⟨neq,i,l,e⟩ := other x a
      obtain ⟨_,y,q,C,u,r,tr⟩ := mem_filter.mp b
      have gx : g x ∈ P := mem_biUnion.mpr ⟨i,l,by simp [e]⟩
      have t := inside gx
      have ne : i ∉ C := fun z => (safe1155 h tr dis u (disjoint_left.mp clear q)).2
        (mem_biUnion.mpr ⟨i,z,by simp [e]⟩)
      exact ⟨gx,mem_filter.mpr ⟨h.mem _ t,y,q,insert i C,insert_subset l u,
        by rw [card_insert_of_notMem ne];omega,
        .more _ _ i (h.mem _ t) (h.inv _ t) e neq ne tr⟩⟩
    have sub : B.image g ⊆ P := image_subset_iff.mpr fun _ m => (pair _ m).1
    have inT := union_subset hs (sub.trans inside)
    have q : (H ∪ B.image g).image p ⊆ F (j+1) := by
      apply image_subset_iff.mpr
      intro x m
      rcases mem_union.mp m with a|a
      · exact last _ _ a
      obtain ⟨u,b,rfl⟩ := mem_image.mp a
      exact (pair u b).2
    have b := card_le_card q
    rw [card_image_of_injOn (h.inj.mono inT),card_union_of_disjoint (clear.mono_right sub),
      card_image_of_injOn (inj.mono (show B ⊆ P from inter_subset_left))] at b
    exact b
  have grow (j : ℕ) (l : j ≤ k) : 2*((j+1)*z) ≤ (P ∩ F j).card := by
    induction j with
    | zero =>
      have q := card_le_card (show H.image p ⊆ F 0 from image_subset_iff.mpr (last 0))
      rw [card_image_of_injOn (h.inj.mono hs)] at q
      have := low 0 l
      rw [zero_add,one_mul]
      omega
    | succ j ih =>
      have a := low (j+1) l
      have b := step j
      specialize ih (by omega)
      rw [Nat.add_mul (j+1) 1 z,one_mul z]
      omega
  have u := (grow k (le_refl _)).trans (card_le_card inter_subset_left)
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma alternate1157 (e : Fin n) (k : ℕ) (nz : k • e ≠ 0) (half : 2 • (k • e)=0) :
    ∃ p, links1154 univ p ∧ ∀ x : Fin n, line36 e {x,p x} := by
  classical
  let Y := fun x => univ.filter (fun y : Fin n => ∃ j : ℤ, y=x+j • (e+e))
  have mem (x) : (Y x).Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,0,by simp⟩⟩
  let r := fun x => (Y x).min' (mem x)
  have twice (x) : r (x+e+e)=r x := by
    have eq : Y (x+e+e)=Y x := by
      ext y
      simp only [Y,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨j+1,by rw [add_smul,one_smul];abel⟩
      rintro ⟨j,rfl⟩
      exact ⟨j-1,by rw [sub_smul,one_smul];abel⟩
    unfold r
    simp [eq]
  have diff (x) : r x ≠ r (x+e) := by
    intro eq
    have m (x) : r x ∈ Y x := min'_mem _ _
    obtain ⟨u,l⟩ := (mem_filter.mp (m x)).2
    obtain ⟨v,h⟩ := (mem_filter.mp (m (x+e))).2
    have z (j : ℤ) : k • (j • (e+e))=0 := by
      rw [smul_comm,smul_add,← two_nsmul,half,smul_zero]
    rw [l,h] at eq
    have a := congrArg (fun y : Fin n => k • y) eq
    rw [smul_add,smul_add k (x+e),z,z,add_zero,add_zero,smul_add] at a
    exact nz (add_left_cancel (a.symm.trans (add_zero _).symm))
  let p := fun x => if r x < r (x+e) then x+e else x-e
  have ne : e ≠ 0 := by rintro rfl;exact nz (smul_zero k)
  refine ⟨p,⟨fun _ _ => mem_univ _,?_,?_⟩,?_⟩
  · intro x _
    by_cases h : r x < r (x+e)
    · simp [p,h,twice,not_lt_of_ge h.le]
    have eq : r (x-e)=r (x+e) := by simpa using (twice (x-e)).symm
    have lt := lt_of_le_of_ne (le_of_not_gt h) (diff x).symm
    simp [p,h,eq,lt]
  · intro x _
    unfold p
    split <;> simp [ne]
  intro x
  unfold p
  split
  · exact ⟨x,rfl⟩
  exact ⟨x-e,by rw [sub_add_cancel,pair_comm]⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}
variable {P K : Finset (Fin n)}

theorem uniform1158 (data : data1147 V E H L U I) (sub : K ⊆ E) (pos : K.Nonempty)
    (u : uniform1148 V K) :
    ∃ e p, (∀ i ∈ K, line36 e (V i)) ∧ links1154 univ p ∧ ∀ x : Fin n, line36 e {x,p x} := by
  obtain ⟨e,g⟩ := u
  obtain ⟨i,m⟩ := pos
  obtain ⟨y,l⟩ := g i m
  have third := data.third i (sub m) _ (g i m)
  have ex : ∃ k : ℕ, k • e ≠ 0 ∧ 2 • (k • e)=0 := by
    have r := data.rank i (sub m)
    by_cases b : rank1093 (V i)=2
    · exact ⟨3,by rwa [show 3 • e=e+e+e by abel],by rw [← mul_smul];exact (gen1150 _ _ (g i m) b).2⟩
    have h := (stride1093 _ _ _ l 8).mp (period1130 _ (by unfold rank1093 at *;split_ifs at * <;> omega))
    by_cases a : 4 • e=0
    · by_cases c : 2 • e=0
      · exact ⟨1,by rw [one_smul];intro z;exact third (by simp [z]),by rwa [one_smul]⟩
      exact ⟨2,c,by rw [← mul_smul];exact a⟩
    exact ⟨4,a,by rw [← mul_smul];exact h⟩
  obtain ⟨k,b,c⟩ := ex
  obtain ⟨p,h,f⟩ := alternate1157 e k b c
  exact ⟨e,p,g,h,f⟩

lemma tiles1158 (D T : Finset (Fin n)) (zero : 0 ∉ D) (neg : ∀ a ∈ D, -a ∈ D)
    (tiles : Tiled903 D T) :
    ∃ p, links1154 T p ∧ ∀ x ∈ T, p x-x ∈ D := by
  induction tiles with
  | empty => exact ⟨id,⟨by simp,by simp,by simp⟩,by simp⟩
  | @more A x y d sep _ ih =>
    obtain ⟨p,h,b⟩ := ih
    have ne : x ≠ y := by rintro rfl;exact zero (by simpa using d)
    let f := fun z => if z=x then y else if z=y then x else p z
    have l : f x=y := if_pos rfl
    have r : f y=x := by simp [f,ne.symm]
    have eq (z) (m : z ∈ A) : f z=p z := by
      have g := disjoint_right.mp sep m
      simp only [mem_insert,mem_singleton,not_or] at g
      simp [f,g]
    have good (z) (m : z ∈ {x,y} ∪ A) : f z ∈ {x,y} ∪ A ∧ f (f z)=z ∧ f z ≠ z ∧ f z-z ∈ D := by
      simp only [mem_union,mem_insert,mem_singleton] at m
      rcases m with (rfl|rfl)|a
      · simp [l,r,ne.symm,d]
      · have u : x-z ∈ D := by simpa using neg _ d
        simp [l,r,ne,u]
      rw [eq _ a,eq _ (h.mem _ a)]
      exact ⟨mem_union_right _ (h.mem _ a),h.inv _ a,h.ne _ a,b _ a⟩
    exact ⟨f,⟨fun z m => (good z m).1,fun z m => (good z m).2.1,fun z m => (good z m).2.2.1⟩,
      fun z m => (good z m).2.2.2⟩
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {V : Fin n → Finset (Fin n)} {E H : Finset (Fin n)} {L U I : ℕ}
variable {P K : Finset (Fin n)}

theorem dual1159 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (K : Finset (Fin n)) (sub : K ⊆ A)
    (g : Fin n) (nz : 4 • g ≠ 0) (third : g+g+g ≠ 0) (period : 6 • g=0)
    (all : ∀ i ∈ K, line36 g (V i) ∨ line36 (g+g+g) (V i)) :
    let T := (used981 V K w)ᶜ
    ∃ p, links1154 T p ∧ ∀ x ∈ T, line36 g {x,p x} ∨ line36 (g+g+g) {x,p x} := by
  classical
  intro T
  have ne : g ≠ 0 := by rintro rfl;exact nz (smul_zero _)
  have cl : closed903 (colors910 g) := closed910 (.inl (by rwa [show g+g+g+(g+g+g)=6 • g by abel]))
  have zero : 0 ∉ colors910 g := by simp only [colors910,mem_insert,mem_singleton,eq_neg_iff_add_eq_zero,zero_add];tauto
  let R := fun i => shift (V i) (w i)
  have pick (i : Fin n) : ∃ d, i ∈ K → d ∈ colors910 g ∧ line36 d (R i) := by
    by_cases h : i ∈ K
    · rcases all i h with a|a
      · exact ⟨g,fun _ => ⟨by simp [colors910],copy1105 _ g a (w i)⟩⟩
      exact ⟨g+g+g,fun _ => ⟨by simp [colors910],copy1105 _ _ a (w i)⟩⟩
    exact ⟨0,fun c => (h c).elim⟩
  choose e he using pick
  have placed' : MatchingOn K e univ R :=
    ⟨fun i m => ⟨(he i m).2,subset_univ _⟩,fun i m j p => ok i (sub m) j (sub p)⟩
  have tiles : Tiled903 (colors910 g) T := by
    have l := complete903 (show g ∈ colors910 g by simp [colors910]) (neg910 g) cl zero placed'
      (fun i m => (he i m).1)
    rwa [show T=univ \ K.biUnion R by ext;simp [T,used981,R]]
  obtain ⟨p,h,f⟩ := tiles1158 _ _ zero (neg910 g) tiles
  refine ⟨p,h,?_⟩
  intro x m
  have b := f x m
  have line (d : Fin n) (z : p x-x=d) : line36 d {x,p x} :=
    ⟨x,by rw [← z,add_sub_cancel]⟩
  simp only [colors910,mem_insert,mem_singleton] at b
  rcases b with r|r|r|r
  · exact .inl (line _ r)
  · exact .inl (reverse1114 _ _ (line _ r))
  · exact .inr (line _ r)
  exact .inr (reverse1114 _ _ (line _ r))
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

lemma move1160 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (t i : Fin n) (miss : t ∉ A) (m : i ∈ A)
    (x z h : Fin n) (old : shift (V i) (w i)={z,h}) (ne : z ≠ h)
    (fit : ∃ a, shift (V t) a={x,z}) (free : x ∉ used981 V A w) :
    ∃ f, placed V (replace1102 A t i) f ∧ (∀ j ∈ A, f j=w j) ∧
      used981 V (replace1102 A t i) f ⊆ insert x (used981 V A w) ∧ h ∉ used981 V (replace1102 A t i) f := by
  let B := A.erase i
  have sub : used981 V B w ⊆ used981 V A w := biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have old' : placed V B w := fun _ p _ q => ok _ (mem_of_mem_erase p) _ (mem_of_mem_erase q)
  have absent (u) (l : u ∈ shift (V i) (w i)) : u ∉ used981 V B w :=
    notin1155 (R:=fun j => shift (V j) (w j)) (S:=A) (fun _ a _ b => ok _ a _ b)
      (erase_subset i A) i m (notMem_erase _ _) u l
  have a : z ∈ shift (V i) (w i) := by simp [old]
  have b : h ∈ shift (V i) (w i) := by simp [old]
  have zmem : z ∈ used981 V A w := mem_biUnion.mpr ⟨i,m,a⟩
  have hmem : h ∈ used981 V A w := mem_biUnion.mpr ⟨i,m,b⟩
  obtain ⟨f,p,r,c⟩ := place1117 V B w old' t {x,z} fit (by
    intro u l
    rcases mem_insert.mp l with e|e
    · rw [e];exact fun g => free (sub g)
    rw [mem_singleton.mp e];exact absent _ a)
  refine ⟨f,p,fun j l => r j (fun e => miss (e ▸ l)),c.trans ?_,?_⟩
  · exact union_subset (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem zmem)))
      (sub.trans (subset_insert _ _))
  intro l
  have q := (mem_union.mp (c l)).resolve_right (absent _ b)
  rcases mem_insert.mp q with u|u
  · exact free (u ▸ hmem)
  exact ne (mem_singleton.mp u).symm
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

def supply1161 (V : Fin n → Finset (Fin n)) (Z T : Finset (Fin n)) (p : Fin n → Fin n)
    (eligible : Fin n → Prop) (k : ℕ) (stable : Prop) :=
  ∀ (A : Finset (Fin n)) (t : Fin n) (w : Fin n → Fin n), insert t A=Z → t ∉ A →
    placed V A w → eligible t → ∀ C ⊆ A, C.card ≤ k →
    ∀ x ∈ T, ∀ y, x ∉ used981 V A w → y ∉ used981 V A w →
    ∃ B j v, insert j B=Z ∧ j ∉ B ∧ placed V B v ∧ C ⊆ B ∧ (∀ i ∈ C, v i=w i) ∧
      x ∉ used981 V B v ∧ y ∉ used981 V B v ∧ (∃ a, shift (V j) a={x,p x}) ∧
      (stable → B=A ∧ j=t ∧ v=w)

theorem walk1161 (V : Fin n → Finset (Fin n)) (Z : Finset (Fin n)) (eligible : Fin n → Prop)
    (k : ℕ) (stable : Prop) (give : supply1161 V Z T p eligible k stable)
    (neq : x ≠ y) (tr : trail1154 T p R x y C)
    (A : Finset (Fin n)) (t : Fin n) (w : Fin n → Fin n) (full : insert t A=Z) (miss : t ∉ A)
    (ok : placed V A w) (can : eligible t) (sub : C ⊆ A) (small : C.card ≤ k)
    (rows : ∀ i ∈ C, eligible i ∧ shift (V i) (w i)=R i)
    (a : x ∉ used981 V A w) (b : y ∉ used981 V A w) :
    ∃ f, placed V Z f ∧ (stable → (∀ i ∈ A, i ∉ C → f i=w i) ∧
      used981 V Z f ⊆ {x,y} ∪ used981 V A w) := by
  induction tr generalizing A t w with
  | last x y m link =>
    obtain ⟨B,j,v,u,d,l,_,_,fx,fy,fit,s⟩ := give A t w full miss ok can _ sub small x m y a b
    rw [link] at fit
    obtain ⟨f,g,r,h⟩ := place1117 V B v l j {x,y} fit (by
      intro z p
      rcases mem_insert.mp p with q|q
      · rwa [q]
      rwa [mem_singleton.mp q])
    rw [← u]
    refine ⟨f,g,fun st => ?_⟩
    obtain ⟨rfl,rfl,rfl⟩ := s st
    exact ⟨fun i p _ => r i (by rintro rfl;contradiction),h⟩
  | @more h y C x z i m link row diff fresh _ ih =>
    obtain ⟨B,j,v,u,d,l,c,e,fx,fy,fit,s⟩ := give A t w full miss ok can _ sub small x m y a b
    rw [link] at fit
    have mi := mem_insert_self i C
    have q := (rows i mi).2
    rw [row,← e i mi] at q
    obtain ⟨f,pf,same,cut,fh⟩ := move1160 V B v l j i d (c mi) x z h q diff fit fx
    let D := replace1102 B j i
    have all : insert i D=Z := by unfold D replace1102;rw [insert_comm,insert_erase (c mi),u]
    have ni : i ∉ D := by
      have ne : i ≠ j := fun r => d (r ▸ c mi)
      simp [D,replace1102,ne]
    have cd : C ⊆ D := fun j g => mem_insert_of_mem (mem_erase.mpr
      ⟨fun r => fresh (r ▸ g),c (mem_insert_of_mem g)⟩)
    have fy' : y ∉ used981 V D f := by
      intro g
      have yx := (mem_insert.mp (cut g)).resolve_right fy
      exact neq yx.symm
    obtain ⟨g,pg,out⟩ := ih (by intro eq;exact fy (mem_biUnion.mpr ⟨i,c mi,by rw [q,← eq];simp⟩)) D i f all ni pf (rows i mi).1 cd
      ((card_le_card (subset_insert _ _)).trans small) (by
        intro j r
        have l : j ∈ insert i C := mem_insert_of_mem r
        rw [same _ (c l),e _ l];exact rows j l) fh fy'
    refine ⟨g,pg,fun st => ?_⟩
    obtain ⟨rfl,rfl,rfl⟩ := s st
    obtain ⟨eg,ug⟩ := out st
    constructor
    · intro a ma na
      have ne : a ≠ i := fun b => na (mem_insert.mpr (.inl b))
      rw [eg _ (mem_insert_of_mem (mem_erase.mpr ⟨ne,ma⟩)) (fun b => na (mem_insert_of_mem b)),same _ ma]
    apply ug.trans
    have mem : h ∈ used981 V B v := mem_biUnion.mpr ⟨i,c mi,by simp [q]⟩
    intro z mz
    rcases mem_union.mp mz with a|a
    · simp only [mem_insert,mem_singleton] at a
      rcases a with rfl|rfl <;> simp [mem]
    rcases mem_insert.mp (cut a) with e|e
    · simp [e]
    exact mem_union_right _ e
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

lemma contact1162 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (ok : placed V A w) (t : Fin n) (x d : Fin n) (line : V t={x,x+d})
    (no : ¬∃ g, placed V (insert t A) g) (L : ℕ) (pay : shortfall1094 V A w d ≤ L)
    (J : Finset (Fin n)) (sub : J ⊆ A) (two : ∀ i ∈ J, (V i).card=2)
    (many : L+4 < 2*J.card) (a b : Fin n) :
    ∃ i ∈ J, ∃ z ∈ shift (V i) (w i), ∃ h ∉ used981 V A w, h ≠ a ∧ h ≠ b ∧ line36 d {z,h} := by
  let R := fun i => shift (V i) (w i)
  let H := (used981 V A w)ᶜ
  let F : Finset (Fin n) := {a,b}
  have small : F.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have f := edge1086 _ _ _ _ line (stuck981 V A w ok t no).1
  have limit := (total1136 V A w ok F d f).1
  by_contra nohit
  have point (i) (m : i ∈ J) : 2 ≤ deficit1087 H d (R i)+cost (R i) F d := by
    have cap (u) (l : u=d ∨ u= -d) : hit (R i) H u ⊆ hit (R i) F u := by
      intro z p
      obtain ⟨s,r⟩ := mem_filter.mp p
      refine mem_filter.mpr ⟨s,?_⟩
      by_contra h
      simp only [F,mem_insert,mem_singleton,not_or] at h
      apply nohit
      refine ⟨i,m,z,s,_,mem_compl.mp r,h.1,h.2,?_⟩
      rcases l with rfl|rfl
      · exact ⟨z,rfl⟩
      exact reverse1114 _ _ ⟨z,rfl⟩
    have u : cost (R i) H d ≤ cost (R i) F d :=
      Nat.add_le_add (card_le_card (cap _ (.inl rfl))) (card_le_card (cap _ (.inr rfl)))
    rw [deficit1087,if_pos (show (R i).card=2 from (shift_size _ _).trans (two i m))]
    omega
  have l := (sum_le_sum point).trans (sum_le_sum_of_subset sub)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at l
  have z := l.trans (Nat.add_le_add pay limit)
  omega
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

omit [NeZero n] in
lemma waiting1163 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (miss : t ∉ A) (two : (V t).card=2) :
    (waiting1094 V (insert t A)).card+1=(waiting1094 V A).card := by
  have eq : waiting1094 V (insert t A)=(waiting1094 V A).erase t := by
    ext x; simp [waiting1094];tauto
  rw [eq,card_erase_add_one (show t ∈ waiting1094 V A from mem_filter.mpr ⟨mem_univ _,two,miss⟩)]

def can1163 (V : Fin n → Finset (Fin n)) (T : Finset (Fin n)) (p : Fin n → Fin n) (i : Fin n) :=
  ((V i).card=2 ∧ rank1093 (V i)=3) ∨ ∀ x ∈ T, ∃ a, shift (V i) a={x,p x}

def stock1163 (V : Fin n → Finset (Fin n)) (Z T : Finset (Fin n)) (p : Fin n → Fin n) (L k : ℕ) :=
  ∀ x ∈ T, ∃ J ⊆ Z, L+4+2*k < 2*J.card ∧
    ∀ i ∈ J, (V i).card=2 ∧ rank1093 (V i) ≠ 3 ∧ ∃ a, shift (V i) a={x,p x}

theorem supply1163 (V : Fin n → Finset (Fin n)) (Z T : Finset (Fin n)) (p : Fin n → Fin n)
    (L k : ℕ) (large : ∀ i ∈ Z, 2 ≤ (V i).card)
    (price : L+6*((waiting1094 V Z).card+1)+2*n=(∑ j, wt944 (V j).card)+2)
    (no : ¬∃ g, placed V Z g) (stock : stock1163 V Z T p L k) :
    supply1161 V Z T p (can1163 V T p) k False := by
  intro A t w eq miss ok can C sub small x m y hx hy
  rcases can with ⟨two,rk⟩|fit
  swap
  · exact ⟨A,t,w,eq,miss,ok,sub,fun _ _ => rfl,hx,hy,fit x m,False.elim⟩
  subst Z
  obtain ⟨u,d,line,_⟩ := pair1092 _ two
  obtain ⟨J,c,many,b⟩ := stock x m
  have ja : J ⊆ A := fun i l => (mem_insert.mp (c l)).resolve_left
    (fun z => (b i l).2.1 (by rwa [z]))
  have pay := loss1094 V A w ok (fun i l => large i (mem_insert_of_mem l)) t no u d line (by omega)
  simp only [rk,show orbitWidth1093 3=5 from rfl,ordinary1088] at pay
  rw [waiting1163 V A t miss two] at price
  have enough : L+4 < 2*(J \ C).card := by have := le_card_sdiff C J;omega
  obtain ⟨i,l,z,a,h,f,hx',hy',g⟩ :=
    contact1162 V A w ok t u d line no L (by omega) _ (sdiff_subset.trans ja)
      (fun i r => (b i (mem_sdiff.mp r).1).1) enough x y
  obtain ⟨mi,ni⟩ := mem_sdiff.mp l
  obtain ⟨q,r⟩ := card_eq_one.mp (show ((shift (V i) (w i)).erase z).card=1 by
    rw [card_erase_of_mem a,shift_size,(b i mi).1])
  have row : shift (V i) (w i)={z,q} := by rw [← r,insert_erase a]
  have ne : z ≠ q := by
    intro e
    have sz := (shift_size (V i) (w i)).trans (b i mi).1
    simp [row,e] at sz
  obtain ⟨v,pv,same,cut,_⟩ := move1160 V A w ok t i miss (ja mi) h z q row ne
    (translate1117 _ _ d ⟨u,line⟩ (by rw [pair_comm];exact g)) f
  refine ⟨replace1102 A t i,i,v,(replace1104 V A t i miss two (ja mi) (b i mi).1).1,?_,pv,
    fun j p => mem_insert_of_mem (mem_erase.mpr ⟨fun e => ni (e ▸ p),sub p⟩),fun j p => same j (sub p),
    fun l => hx' ((mem_insert.mp (cut l)).resolve_right hx).symm,
    fun l => hy' ((mem_insert.mp (cut l)).resolve_right hy).symm,(b i mi).2.2,False.elim⟩
  have it : i ≠ t := fun e => miss (e ▸ ja mi)
  simp [replace1102,it]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

theorem path1164 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (stage : stage1095 V A t) (ok : placed V A w)
    (ord : rank1093 (V t)=3) (L k z : ℕ)
    (price : L+6*(waiting1094 V A).card+2*n=(∑ j, wt944 (V j).card)+2)
    (links : links1154 T p) (stock : stock1163 V (insert t A) T p L k)
    (sub : S ⊆ rows1122 V A) (allowed : ∀ i ∈ S, can1163 V T p i)
    (hs : (used981 V A w)ᶜ ⊆ T) (inside : used981 V S w ⊆ T)
    (room : T.card+2*z ≤ 2*(used981 V A w)ᶜ.card+2*S.card) (short : S.card < (k+1)*z) :
    ∃ g, placed V (insert t A) g := by
  by_contra no
  let R := fun i => shift (V i) (w i)
  have sa : S ⊆ A := sub.trans (filter_subset _ _)
  have size (i) (m : i ∈ S) : (R i).card=2 := (shift_size _ _).trans (mem_filter.mp (sub m)).2
  have dis : Set.PairwiseDisjoint (S : Set (Fin n)) R := fun _ a _ b => ok _ (sa a) _ (sa b)
  have clear : Disjoint (used981 V A w)ᶜ (S.biUnion R) := disjoint_left.mpr fun _ l q =>
    mem_compl.mp l (biUnion_subset_biUnion_of_subset_left R sa q)
  obtain ⟨x,a,y,b,C,c,m,tr⟩ := route1156 links size dis hs clear inside k z room short
  have miss := stage.2.2.1
  have two := stage.2.2.2.1
  have large (i) (q : i ∈ insert t A) : 2 ≤ (V i).card := by
    rcases mem_insert.mp q with rfl|r
    · exact two.ge
    exact stage.1 _ r
  have give := supply1163 V (insert t A) T p L k large (by rwa [waiting1163 V A t miss two]) no stock
  obtain ⟨g,l,_⟩ := walk1161 V (insert t A) _ k False give
    (safe1155 links tr dis c (disjoint_left.mp clear b)).1 tr A t w rfl miss ok (.inl ⟨two,ord⟩)
    (c.trans sa) m (fun i l => ⟨allowed i (c l),rfl⟩) (mem_compl.mp a) (mem_compl.mp b)
  exact no ⟨g,l⟩
end Gap

namespace Gap

theorem single1165 (p r L m f T x z q u : ℕ)
    (wait : 0 < r) (price : 250*(L+6*r) ≤ 17*p+500)
    (sum : m+r+f+x=p) (big : f+f ≤ 2*x+L+4)
    (paid : 2*f ≤ 2*T+3*L+6)
    (paths : 3*p+50*L+325*r+25*T ≤ 25*(z+4+f))
    (endpoints : 3*p+50*L+325*r+25*T ≤ 25*(q+4+f+u))
    (poor : 8*(4*L+14) ≤ 3*m → u ≤ 2*(L+4)) :
    (8*(4*L+14) ≤ 3*m ∧ 3 ≤ q) ∨
    (p < 5*z ∧ L+12 < 2*x) ∨ (p < 6*z ∧ L+14 < 2*x) ∨ (p < 7*z ∧ L+16 < 2*x) ∨
    (p < 9*z ∧ L+20 < 2*x) := by
  by_cases h : 8*(4*L+14) ≤ 3*m
  · left
    specialize poor h
    by_cases hz : L=0 <;> omega
  · right
    by_cases h1 : L+20 < 2*x
    · right; right; right; omega
    by_cases h2 : L+16 < 2*x
    · right; right; left; omega
    by_cases h3 : L+14 < 2*x
    · right; left; omega
    left;omega

theorem two1165 (p r L m f T x y z v q u : ℕ)
    (wait : 0 < r) (price : 250*(L+6*r) ≤ 17*p+500)
    (sum : m+r+f+x+y=p) (big : y ≤ x) (major : 2*f ≤ 2*(x+y)+L)
    (paid : 2*f ≤ 2*T+3*L+2)
    (paths : 3*p+50*L+325*r+25*T ≤ 25*(z+4+f))
    (alone : 3*p+50*L+325*r+25*T ≤ 25*(v+4+f+y))
    (endpoints : 3*p+50*L+325*r+25*T ≤ 25*(q+4+f+u))
    (poor : 8*(4*L+14) ≤ 3*m → u ≤ 2*(L+4)) :
    (8*(4*L+14) ≤ 3*m ∧ 3 ≤ q) ∨
    (m < 4*z ∧ L+10 < 2*y) ∨ (m < 5*z ∧ L+12 < 2*y) ∨
    (m+x < 7*v ∧ L+16 < 2*x) ∨ (p < 9*v ∧ L+20 < 2*x) ∨
    (m < 3*z ∧ L+8 < 2*y) ∨ (m+x < 4*v ∧ L+10 < 2*x) := by
  by_cases h : 8*(4*L+14) ≤ 3*m
  · left; specialize poor h; omega
  · right
    by_cases h1 : L+12 < 2*y
    · right; left; omega
    by_cases h2 : L+10 < 2*y
    · by_cases hm : m < 4*z
      · left; omega
      · right; right; right; omega
    right; right
    by_cases h3 : L+20 < 2*x
    · right; left; omega
    by_cases h4 : L+16 < 2*x
    · left; omega
    right;right
    by_cases h5 : L+8 < 2*y
    · left;omega
    have mx : 3*m ≤ 32*L+111 := by omega
    have ub : 6*p ≤ 79*L+366+6*r := by omega
    have g : L=0 := by
      by_contra ag
      have l : 1 ≤ L := by omega
      have b : L ≤ 2 := by omega
      by_cases bz : L=2
      · have : m ≤ 58 := by omega
        omega
      have u : x+y ≤ 12 := by omega
      omega
    have l : 12 ≤ v := by omega
    right; omega

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

def socket1166 (V : Fin n → Finset (Fin n)) (T : Finset (Fin n)) (p : Fin n → Fin n) (i : Fin n) :=
  ∀ x ∈ T, ∃ a, shift (V i) a={x,p x}

def source1166 (V : Fin n → Finset (Fin n)) (w : Fin n → Fin n) (t i h : Fin n) :=
  ∃ z ∈ shift (V i) (w i), ∃ a, shift (V t) a={h,z}

lemma sourceOf1166 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (w : Fin n → Fin n)
    (t i d : Fin n) (line : line36 d (V t))
    (touch : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d) :
    ∃ h ∉ used981 V A w, source1166 V w t i h := by
  obtain ⟨x,l⟩ := line
  obtain ⟨z,m,h,b,a,g⟩ := touch1102 _ _ x d touch
  exact ⟨h,b,z,m,-a,by rw [l,g,pair_comm]⟩

lemma plug1166 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (miss : t ∉ A)
    (i h : Fin n) (m : i ∈ A) (two : (V i).card=2) (src : source1166 V w t i h)
    (free : h ∉ used981 V A w)
    (tr : trail1154 T p (fun j => shift (V j) (w j)) x y C)
    (sub : C ⊆ A) (ne : i ∉ C)
    (fit : ∀ j ∈ insert i C, socket1166 V T p j)
    (xy : x ≠ y) (a : x ∉ used981 V A w) (b : y ∉ used981 V A w) (xh : x ≠ h) (yh : y ≠ h) :
    ∃ f, placed V (insert t A) f ∧ (∀ j ∈ A, j ∉ insert i C → f j=w j) ∧
      used981 V (insert t A) f ⊆ {x,y} ∪ insert h (used981 V A w) := by
  obtain ⟨z,u,l⟩ := src
  obtain ⟨q,r⟩ := card_eq_one.mp (show ((shift (V i) (w i)).erase z).card=1 by
    rw [card_erase_of_mem u,shift_size,two])
  have row : shift (V i) (w i)={z,q} := by rw [← r,insert_erase u]
  have nz : z ≠ q := by
    intro e
    have sz := (shift_size (V i) (w i)).trans two
    simp [row,e] at sz
  obtain ⟨v,pv,same,cut,_⟩ := move1160 V A w ok t i miss m h z q row nz l free
  let B := replace1102 A t i
  have full : insert i B=insert t A := by unfold B replace1102;rw [insert_comm,insert_erase m]
  have ni : i ∉ B := by
    have it : i ≠ t := fun e => miss (e ▸ m)
    simp [B,replace1102,it]
  have cb : C ⊆ B := fun j g => mem_insert_of_mem (mem_erase.mpr ⟨fun e => ne (e ▸ g),sub g⟩)
  have give : supply1161 V (insert t A) T p (socket1166 V T p) C.card True := by
    intro J s f eq out ok fill D sd _ u mu _ g h
    exact ⟨J,s,f,eq,out,ok,sd,fun _ _ => rfl,g,h,fill u mu,fun _ => ⟨rfl,rfl,rfl⟩⟩
  obtain ⟨f,g,st⟩ := walk1161 V _ _ _ _ give xy tr B i v full ni pv (fit _ (mem_insert_self _ _))
    cb le_rfl (fun j l => ⟨fit j (mem_insert_of_mem l),by rw [same _ (sub l)]⟩)
    (fun g => xh ((mem_insert.mp (cut g)).resolve_right a))
    (fun g => yh ((mem_insert.mp (cut g)).resolve_right b))
  obtain ⟨eq,bound⟩ := st trivial
  refine ⟨f,g,?_,bound.trans (union_subset_union (Subset.refl _) cut)⟩
  intro j l r
  simp only [mem_insert,not_or] at r
  rw [eq j (mem_insert_of_mem (mem_erase.mpr ⟨r.1,l⟩)) r.2,same _ l]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

structure repair1167 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (D E W : Finset (Fin n)) : Prop where
  ok : placed V A w
  miss : t ∉ A
  info : ∀ i ∈ E, i ∈ A ∧ (V i).card=2 ∧ i ∉ D ∧ ∃ h ∉ used981 V A w, source1166 V w t i h
  free : Disjoint W (used981 V E w)
  solve : ∀ (T : Finset (Fin n)) (p : Fin n → Fin n) (i h : Fin n), i ∈ E →
    h ∉ used981 V A w → source1166 V w t i h →
    ∀ x ∈ W, ∀ y ∈ W, x ≠ y → x ≠ h → y ≠ h →
    ∀ C ⊆ E, i ∉ C → (∀ j ∈ insert i C, socket1166 V T p j) →
    trail1154 T p (fun j => shift (V j) (w j)) x y C → ∃ g, placed V (insert t A) g

lemma prepare1167 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (ok : placed V A w) (miss : t ∉ A) (d : Fin n) (line : line36 d (V t))
    (D : Finset (Fin n)) (sub : D ⊆ A) (e : Fin n → Fin n) (gaps : ∀ i ∈ D, line36 (e i) (V i))
    (L : ℕ) (net : network1114 D (fun i => shift (V i) (w i)) (used981 V A w)ᶜ e L)
    (Z : Finset (Fin n)) (zd : Z ⊆ D) (hub : Fin n → Fin n)
    (loc : ∀ i ∈ Z, hub i ∈ shift (V i) (w i))
    (pop : ∀ i ∈ Z, 4*L+14 < (reaches1114 D (used981 V A w)ᶜ e (hub i)).card)
    (E : Finset (Fin n)) (sq : E ⊆ rows1122 V A) (dis : Disjoint E D)
    (touch : ∀ i ∈ E, 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d) :
    repair1167 V A t w D E (reserve1119 A (fun i => shift (V i) (w i)) Z hub)ᶜ := by
  let R := fun i => shift (V i) (w i)
  let H := (used981 V A w)ᶜ
  let W := (reserve1119 A R Z hub)ᶜ
  have ea : E ⊆ A := sq.trans (filter_subset _ _)
  refine ⟨ok,miss,fun i m => ⟨ea m,(mem_filter.mp (sq m)).2,disjoint_left.mp dis m,
    sourceOf1166 V A w t i d line (touch i m)⟩,?_,?_⟩
  · apply disjoint_left.mpr
    intro x m g
    obtain ⟨j,l,b⟩ := mem_biUnion.mp g
    exact mem_compl.mp m (mem_biUnion.mpr ⟨j,ea l,by rw [if_neg (fun p => disjoint_left.mp dis l (zd p))];exact b⟩)
  intro T p i h mi fh src x a y b xy xh yh J sj ni fit tr
  let S : Finset (Fin n) := {x,y}
  have clear : Disjoint S (reserve1119 A R Z hub) := disjoint_left.mpr (by
    intro u l
    rcases mem_insert.mp l with e|e
    · rw [e];exact mem_compl.mp a
    rw [mem_singleton.mp e];exact mem_compl.mp b)
  obtain ⟨C,c,ca,bound,protect,vac⟩ := unseat1119 V A w ok Z hub S (card_pair xy).le clear
  have ec : E ⊆ A \ C := fun _ m => mem_sdiff.mpr ⟨ea m,fun l => disjoint_left.mp dis m (zd (c l))⟩
  have old : placed V (A \ C) w := fun _ p _ q => ok _ (mem_sdiff.mp p).1 _ (mem_sdiff.mp q).1
  have u : used981 V (A \ C) w ⊆ used981 V A w := biUnion_subset_biUnion_of_subset_left _ sdiff_subset
  obtain ⟨f,g,same,cut⟩ := plug1166 V _ t w old (fun l => miss (mem_sdiff.mp l).1)
    i h (ec mi) (mem_filter.mp (sq mi)).2 src (fun l => fh (u l)) tr (sj.trans ec) ni fit xy
    (vac x (by simp [S])) (vac y (by simp [S])) xh yh
  have away (j) (m : j ∈ C) : hub j ∉ used981 V (insert t (A \ C)) f := by
    intro l
    have r := (mem_union.mp (cut l)).resolve_left (protect j m)
    have ne : hub j ≠ h := fun q => fh (mem_biUnion.mpr ⟨j,ca m,by rw [← q];exact loc j (c m)⟩)
    obtain ⟨k,p,b⟩ := mem_biUnion.mp ((mem_insert.mp r).resolve_left ne)
    obtain ⟨a,q⟩ := mem_sdiff.mp p
    exact disjoint_left.mp (ok k a j (ca m) (fun l => q (l.symm ▸ m))) b (loc j (c m))
  have pack := restore1118 net V gaps hub 3 C (fun _ m => zd (c m)) (fun _ m => loc _ (c m))
    (fun j m => by have := pop j (c m);omega) _ f g away C (insert h (S ∩ H)) (Subset.refl _)
    (by omega) (by have := card_insert_le h (S ∩ H);unfold H at *;omega)
    (by
      intro j m q
      have l := mem_sdiff.mpr ⟨sub m,q⟩
      have z : j ∉ insert i J := fun r => disjoint_left.mp dis ((insert_subset mi sj) r) m
      exact ⟨mem_insert_of_mem l,by rw [same j l z]⟩)
    (by
      intro z m g
      obtain ⟨a,q⟩ := mem_sdiff.mp m
      rcases mem_union.mp (cut g) with r|r
      · exact q (mem_insert_of_mem (mem_inter.mpr ⟨r,a⟩))
      rcases mem_insert.mp r with l|l
      · exact q (mem_insert.mpr (.inl l))
      exact mem_compl.mp a (u l))
  rwa [union_insert,union_sdiff_of_subset ca] at pack
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

variable {V : Fin n → Finset (Fin n)} {A D E W X Y : Finset (Fin n)} {t : Fin n} {w : Fin n → Fin n}

lemma one1168 (rep : repair1167 V A t w D E W)
    (sub : X ⊆ E) (pos : X.Nonempty) (links : links1154 univ p)
    (fit : ∀ i ∈ X, socket1166 V univ p i) (room : n+6 ≤ 2*W.card+2*X.card) :
    ∃ g, placed V (insert t A) g := by
  obtain ⟨i,m⟩ := pos
  obtain ⟨_,_,_,h,fh,src⟩ := rep.info i (sub m)
  let R := fun i => shift (V i) (w i)
  let J := X.erase i
  have sj : J ⊆ E := (erase_subset _ _).trans sub
  have size (j) (l : j ∈ J) : (R j).card=2 := (shift_size _ _).trans (rep.info j (sj l)).2.1
  have dis : Set.PairwiseDisjoint (J : Set (Fin n)) R :=
    fun a b c d => rep.ok a (rep.info a (sj b)).1 c (rep.info c (sj d)).1
  have clear : Disjoint (W.erase h) (J.biUnion R) :=
    rep.free.mono (erase_subset _ _) (biUnion_subset_biUnion_of_subset_left _ sj)
  have count : (univ : Finset (Fin n)).card+2*1 ≤ 2*(W.erase h).card+2*J.card := by
    have q : J.card+1=X.card := card_erase_add_one m
    rw [card_univ,Fintype.card_fin,card_erase_eq_ite]
    split <;> omega
  obtain ⟨x,a,y,b,C,c,_,tr⟩ := route1156 links size dis (subset_univ _) clear (subset_univ _) J.card 1 count (by omega)
  obtain ⟨xh,l⟩ := mem_erase.mp a
  obtain ⟨yh,r⟩ := mem_erase.mp b
  exact rep.solve _ _ i h (sub m) fh src x l y r (safe1155 links tr dis c (disjoint_left.mp clear b)).1
    xh yh C (c.trans sj) (fun u => notMem_erase i X (c u))
    (fun j q => fit j (insert_subset m (c.trans (erase_subset _ _)) q)) tr

lemma two1168 (rep : repair1167 V A t w D E W)
    (links : links1154 T p) (inside : W ⊆ T) (room : T.card+6 ≤ 2*W.card)
    (i j : Fin n) (mi : i ∈ E) (mj : j ∈ E)
    (fit : ∀ x ∈ T, (∃ a, shift (V i) a={x,p x}) ∨ ∃ a, shift (V j) a={x,p x}) :
    ∃ g, placed V (insert t A) g := by
  obtain ⟨_,_,_,a,fa,sa⟩ := rep.info i mi
  obtain ⟨_,_,_,b,fb,sb⟩ := rep.info j mj
  let G := W \ {a,b}
  have gt : G ⊆ T := sdiff_subset.trans inside
  have l : T.card < 2*G.card := by
    have q := le_card_sdiff ({a,b} : Finset (Fin n)) W
    have r := card_insert_le a ({b} : Finset (Fin n))
    rw [card_singleton] at r
    unfold G;omega
  have found : ∃ x ∈ G, p x ∈ G := by
    by_contra! h
    have dis : Disjoint G (G.image p) := disjoint_right.mpr (by
      intro y m;obtain ⟨x,g,rfl⟩ := mem_image.mp m;exact h x g)
    have cap := card_le_card (union_subset gt (show G.image p ⊆ T from image_subset_iff.mpr
      fun x g => links.mem _ (gt g)))
    rw [card_union_of_disjoint dis,card_image_of_injOn (links.inj.mono gt)] at cap
    omega
  obtain ⟨x,g,r⟩ := found
  have m := gt g
  simp only [G,mem_sdiff,mem_insert,mem_singleton,not_or] at g r
  have pick (k h) (mk : k ∈ E) (f : h ∉ used981 V A w) (s : source1166 V w t k h)
      (u : x ≠ h) (v : p x ≠ h) (l : ∃ a, shift (V k) a={x,p x}) :
      ∃ g, placed V (insert t A) g := by
    let B : Finset (Fin n) := {x}
    exact rep.solve B p k h mk f s x g.1 _ r.1 (links.ne x m).symm u v ∅ (empty_subset _) (by simp)
      (by simp [socket1166,B,l]) (.last _ _ (by simp [B]) rfl)
  exact (fit x m).elim (pick i a mi fa sa g.2.1 r.2.1) (pick j b mj fb sb g.2.2 r.2.2)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

structure state1169 (V : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (t : Fin n)
    (w : Fin n → Fin n) (D E W : Finset (Fin n)) (L U I p r u : ℕ) : Prop where
  even : n%2=0
  stage : stage1095 V A t
  ok : placed V A w
  ord : rank1093 (V t)=3
  price : L+6*(waiting1094 V A).card+2*n=(∑ j, wt944 (V j).card)+2
  data : data1147 V E (used981 V A w)ᶜ L U I
  ready : 8*(4*L+14) ≤ 3*D.card → repair1167 V A t w D E W
  small : D ⊆ rows1122 V A
  big : E ⊆ rows1122 V A
  regular : ∀ i ∈ D, rank1093 (V i)=3
  wait : 0 < r
  cost : 250*(L+6*r) ≤ 17*p+500
  sum : D.card+E.card+I+r=p
  room : 3*p+50*L+325*r+25*U+25*(n/2) ≤ 25*((used981 V A w)ᶜ.card+p-r+4)
  direct : 3*p+50*L+325*r+25*U+25*(n/2) ≤ 25*(W.card+E.card+I+4+u)
  poor : 8*(4*L+14) ≤ 3*D.card → u ≤ 2*(L+4)

variable {V : Fin n → Finset (Fin n)} {A D E W X Y : Finset (Fin n)} {t : Fin n} {w : Fin n → Fin n}

variable {L U I N r u : ℕ}

lemma state1169.sep (s : state1169 V A t w D E W L U I N r u) : Disjoint D E :=
  disjoint_left.mpr fun i m l => s.data.rank i l (s.regular i m)

lemma mono1169 (s : state1169 V A t w D E W L U I N r u) (sub : X ⊆ E) (pos : X.Nonempty)
    (uni : uniform1148 V X) (k z : ℕ)
    (count : n+2*z ≤ 2*(used981 V A w)ᶜ.card+2*(D.card+X.card))
    (short : D.card+X.card < (k+1)*z) (many : L+4+2*k < 2*X.card) :
    ∃ g, placed V (insert t A) g := by
  obtain ⟨e,f,g,h,b⟩ := uniform1158 s.data sub pos uni
  have fit (i) (m : i ∈ X) := fun x => translate1117 _ _ _ (g i m) (b x)
  have both : D ∪ X ⊆ rows1122 V A := union_subset s.small (sub.trans s.big)
  have all : X ⊆ insert t A := ((sub.trans s.big).trans (filter_subset _ _)).trans (subset_insert _ _)
  have stock : stock1163 V (insert t A) univ f L k := fun x _ =>
    ⟨X,all,many,fun i m => ⟨s.data.size i (sub m),s.data.rank i (sub m),fit i m x⟩⟩
  have size := card_union_of_disjoint (s.sep.mono_right sub)
  refine path1164 V A t w s.stage s.ok s.ord L k z s.price h stock both ?_ (subset_univ _)
    (subset_univ _) (by rwa [card_univ,Fintype.card_fin,size]) (by rwa [size])
  intro i m
  rcases mem_union.mp m with l|l
  · exact .inl ⟨(mem_filter.mp (s.small l)).2,s.regular i l⟩
  exact .inr (fun x _ => fit i l x)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

variable {V : Fin n → Finset (Fin n)} {A D E W X Y : Finset (Fin n)} {t : Fin n} {w : Fin n → Fin n}

variable {L U I N r u : ℕ}

lemma first1170 (s : state1169 V A t w D E W L U I N r u) (sub : X ⊆ E) (pos : X.Nonempty)
    (uni : uniform1148 V X) (f : ℕ) (size : X.card+f=E.card+I)
    (big : 2*f ≤ 2*X.card+L+4) (paid : 2*f ≤ 2*U+3*L+6) :
    ∃ g, placed V (insert t A) g := by
  let z := (used981 V A w)ᶜ.card+D.card+X.card-n/2
  let q := W.card+X.card-n/2
  have room := s.room
  have direct := s.direct
  have sum := s.sum
  have even := s.even
  have v := single1165 N r L D.card f U X.card z q u s.wait s.cost (by omega) (by omega) paid
    (by unfold z;omega) (by unfold q;omega) s.poor
  have run (k : ℕ) (l : N < (k+1)*z) (b : L+4+2*k < 2*X.card) :
      ∃ g, placed V (insert t A) g := by
    have p : 0 < z := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at l;omega)
    exact mono1169 s sub pos uni k z (by unfold z at *;omega) (by omega) b
  rcases v with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · obtain ⟨e,p,g,h,r⟩ := uniform1158 s.data sub pos uni
    exact one1168 (s.ready a) sub pos h (fun i m x _ => translate1117 _ _ _ (g i m) (r x))
      (by unfold q at b;omega)
  · exact run 4 a (by omega)
  · exact run 5 a (by omega)
  · exact run 6 a (by omega)
  exact run 8 a (by omega)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

variable {V : Fin n → Finset (Fin n)} {A D E W X Y : Finset (Fin n)} {t : Fin n} {w : Fin n → Fin n}

variable {L U I N r u : ℕ}

lemma basis1171 (s : state1169 V A t w D E W L U I N r u) (sub : X ∪ Y ⊆ E) (dis : Disjoint X Y)
    (yp : Y.Nonempty) (sm : Y.card ≤ X.card)
    (g : Fin n) (nz : 4 • g ≠ 0) (k : 6 • g=0)
    (part : ((∀ i ∈ X, line36 g (V i)) ∧ ∀ i ∈ Y, line36 (g+g+g) (V i)) ∨
       ((∀ i ∈ Y, line36 g (V i)) ∧ ∀ i ∈ X, line36 (g+g+g) (V i))) :
    let T := (used981 V (X ∪ Y) w)ᶜ
    T.card+2*(X.card+Y.card)=n ∧ (used981 V A w)ᶜ ⊆ T ∧ used981 V D w ⊆ T ∧
    uniform1148 V X ∧ ∃ f, links1154 T f ∧ ∀ x ∈ T,
      (∀ i ∈ X, ∃ a, shift (V i) a={x,f x}) ∨ ∀ j ∈ Y, ∃ a, shift (V j) a={x,f x} := by
  intro T
  have ka : X ∪ Y ⊆ A := (sub.trans s.big).trans (filter_subset _ _)
  have size : (used981 V (X ∪ Y) w).card=2*(X.card+Y.card) := by
    unfold used981
    rw [used_size V _ w (fun i p j q => s.ok i (ka p) j (ka q)),
      sum_congr rfl (g:=fun _ => 2) (fun i m => s.data.size i (sub m)),sum_const,
      smul_eq_mul,card_union_of_disjoint dis,mul_comm]
  have third : g+g+g ≠ 0 := by
    rcases part with ⟨a,_⟩|⟨a,_⟩
    · obtain ⟨i,m⟩ := card_pos.mp ((card_pos.mpr yp).trans_le sm)
      exact s.data.third i (sub (mem_union_left _ m)) g (a i m)
    obtain ⟨i,m⟩ := yp
    exact s.data.third i (sub (mem_union_right _ m)) g (a i m)
  have good (i) (m : i ∈ X ∪ Y) : line36 g (V i) ∨ line36 (g+g+g) (V i) := by
    rcases part with ⟨a,b⟩|⟨a,b⟩
    · exact (mem_union.mp m).imp (a i) (b i)
    exact (mem_union.mp m).symm.imp (a i) (b i)
  obtain ⟨f,h,l⟩ := dual1159 V A w s.ok _ ka g nz third k good
  refine ⟨?_,?_,?_,?_,f,h,?_⟩
  · have := card_le_univ (used981 V (X ∪ Y) w)
    unfold T
    rw [card_compl,Fintype.card_fin];rw [Fintype.card_fin] at this;omega
  · exact compl_subset_compl.mpr (biUnion_subset_biUnion_of_subset_left _ ka)
  · intro x m
    apply mem_compl.mpr
    intro q
    obtain ⟨i,a,b⟩ := mem_biUnion.mp m
    obtain ⟨j,c,d⟩ := mem_biUnion.mp q
    exact disjoint_left.mp (s.ok i (mem_filter.mp (s.small a)).1 j (ka c)
      (fun e => disjoint_left.mp s.sep a (e.symm ▸ sub c))) b d
  · rcases part with h|h
    · exact ⟨_,h.1⟩
    exact ⟨_,h.2⟩
  intro x m
  rcases part with ⟨a,b⟩|⟨a,b⟩
  · exact (l x m).imp (fun u i p => translate1117 _ _ _ (a i p) u) (fun u j p => translate1117 _ _ _ (b j p) u)
  exact (l x m).symm.imp (fun u i p => translate1117 _ _ _ (b i p) u) (fun u j p => translate1117 _ _ _ (a j p) u)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

variable {V : Fin n → Finset (Fin n)} {A D E W X Y : Finset (Fin n)} {t : Fin n} {w : Fin n → Fin n}

variable {L U I N r u : ℕ}

lemma second1172 (s : state1169 V A t w D E W L U I N r u) (sub : X ∪ Y ⊆ E) (dis : Disjoint X Y)
    (yp : Y.Nonempty) (sm : Y.card ≤ X.card)
    (g : Fin n) (nz : 4 • g ≠ 0) (k : 6 • g=0)
    (part : ((∀ i ∈ X, line36 g (V i)) ∧ ∀ i ∈ Y, line36 (g+g+g) (V i)) ∨
       ((∀ i ∈ Y, line36 g (V i)) ∧ ∀ i ∈ X, line36 (g+g+g) (V i)))
    (f : ℕ) (size : X.card+Y.card+f=E.card+I)
    (major : 2*f ≤ 2*(X.card+Y.card)+L) (paid : 2*f ≤ 2*U+3*L+2) :
    ∃ g, placed V (insert t A) g := by
  let T := (used981 V (X ∪ Y) w)ᶜ
  obtain ⟨len,hs,ins,uni,b,h,fit⟩ := basis1171 s sub dis yp sm g nz k part
  change T.card+2*(X.card+Y.card)=n at len
  let z := (used981 V A w)ᶜ.card+D.card+X.card+Y.card-n/2
  let v := (used981 V A w)ᶜ.card+D.card+X.card-n/2
  let q := W.card+X.card+Y.card-n/2
  have room := s.room
  have direct := s.direct
  have sum := s.sum
  have even := s.even
  have xp := card_pos.mp ((card_pos.mpr yp).trans_le sm)
  have sx : X ⊆ E := subset_union_left.trans sub
  have sy : Y ⊆ E := subset_union_right.trans sub
  have all : E ⊆ insert t A := (s.big.trans (filter_subset _ _)).trans (subset_insert _ _)
  have a := two1165 N r L D.card f U X.card Y.card z v q u s.wait s.cost (by omega)
    sm major paid (by unfold z;omega) (by unfold v;omega) (by unfold q;omega) s.poor
  have one (j : ℕ) (l : D.card+X.card < (j+1)*v) (c : L+4+2*j < 2*X.card) :
      ∃ g, placed V (insert t A) g := by
    have p : 0 < v := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at l;omega)
    exact mono1169 s sx xp uni j v (by unfold v at *;omega) l c
  have two (j : ℕ) (l : D.card < (j+1)*z) (c : L+4+2*j < 2*Y.card) :
      ∃ g, placed V (insert t A) g := by
    have p : 0 < z := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at l;omega)
    have stock : stock1163 V (insert t A) T b L j := by
      intro x m
      rcases fit x m with a|a
      · exact ⟨X,sx.trans all,by omega,fun i l => ⟨s.data.size i (sx l),s.data.rank i (sx l),a i l⟩⟩
      exact ⟨Y,sy.trans all,c,fun i l => ⟨s.data.size i (sy l),s.data.rank i (sy l),a i l⟩⟩
    exact path1164 V A t w s.stage s.ok s.ord L j z s.price h stock s.small
      (fun i m => .inl ⟨(mem_filter.mp (s.small m)).2,s.regular i m⟩)
      hs ins (by change T.card+2*z ≤ _; unfold z at *;omega) l
  rcases a with ⟨a,c⟩|⟨a,c⟩|⟨a,c⟩|⟨a,c⟩|⟨a,c⟩|⟨a,c⟩|⟨a,c⟩
  · have rep := s.ready a
    have wsub : W ⊆ T := fun _ m => mem_compl.mpr (fun l =>
      disjoint_left.mp rep.free m (biUnion_subset_biUnion_of_subset_left _ sub l))
    obtain ⟨i,mi⟩ := xp
    obtain ⟨j,mj⟩ := yp
    exact two1168 rep h wsub (by change T.card+6 ≤ _;unfold q at c;omega) i j (sx mi) (sy mj)
      (fun x m => (fit x m).imp (fun a => a i mi) (fun a => a j mj))
  · exact two 3 a (by omega)
  · exact two 4 a (by omega)
  · exact one 6 a (by omega)
  · exact one 8 (by omega) (by omega)
  · exact two 2 a (by omega)
  exact one 3 a (by omega)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {S H T C : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {p : Fin n → Fin n} {x y : Fin n}

variable {V : Fin n → Finset (Fin n)} {A D E W X Y : Finset (Fin n)} {t : Fin n} {w : Fin n → Fin n}

variable {L U I N r u : ℕ}

lemma finish1173 (s : state1169 V A t w D E W L U I N r u) (pos : E.Nonempty) :
    ∃ g, placed V (insert t A) g := by
  rcases select1153 s.data pos with ⟨X,a,b,c,f,l,q,v⟩|⟨X,Y,a,b,c,h,⟨g,nz,k,y⟩,f,l,q,v⟩
  · exact first1170 s a b c f l q v
  exact second1172 s a b c h g nz k y f l q v

lemma limit1173 (a u t L : ℕ) (pos : 0 < a) (cap : 8*t ≤ 3*a)
    (bound : 2*(u*(a-2*t)) ≤ a*(L+4)) : u ≤ 2*(L+4) := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    a*u ≤ (4*(a-2*t))*u := Nat.mul_le_mul_right _ (by omega)
    _ = 2*(2*(u*(a-2*t))) := by ring
    _ ≤ 2*(a*(L+4)) := Nat.mul_le_mul_left 2 bound
    _ = a*(2*(L+4)) := by ring

theorem mixed1173 (even : n%2=0) : mixed1140 n := by
  intro V _ budget _ A t w x d stage ok line _ _ ex ordinary high
  classical
  by_contra no
  let B := ∑ i, big953 (V i).card
  let p := ∑ i, pair953 (V i).card
  let W := ∑ i, wt944 (V i).card
  let r := (waiting1094 V A).card
  let L := W+2-(2*n+6*r)
  have short : 2*n+6*r+shortfall1094 V A w d ≤ W+2 := by
    simpa only [excess1095,ordinary,show orbitWidth1093 3=5 from rfl,ordinary1088] using ex
  have eq : L+6*r+2*n=W+2 := by unfold L;omega
  have price : 250*W ≤ 500*n+17*p := budget.2.2.1.le
  have room : 50*B+56*p+100*W+50*(∑ i, extra953 (V i).card)<225*n := budget.2.2.2.1
  have pos : 0 < r := card_pos.mpr
    ⟨t,mem_filter.mpr ⟨mem_univ _,stage.2.2.2.1,stage.2.2.1⟩⟩
  let Q := rows1122 V A
  let I := idle1101 V A w d
  let E := exceptional1123 V A w d
  let D := (Q \ I) \ E
  have iq : I ⊆ Q := by
    intro i m
    obtain ⟨p,h,_⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨p,h⟩
  have part : D.card+E.card+I.card+r=p := by
    have e : E ⊆ Q \ I := filter_subset _ _
    unfold D
    rw [card_sdiff_add_card_eq_card e,card_sdiff_add_card_eq_card iq]
    exact count1122 V A
  have dq : D ⊆ Q := fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have sub : D ⊆ A := dq.trans (filter_subset _ _)
  have two (i) (m : i ∈ D) := (mem_filter.mp (dq m)).2
  have ord (i) (m : i ∈ D) : rank1093 (V i)=3 := by
    by_contra h
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,h⟩)
  have touch (i) (m : i ∈ D) : 0 < cost (shift (V i) (w i)) (used981 V A w)ᶜ d :=
    Nat.pos_of_ne_zero fun g => (mem_sdiff.mp (mem_sdiff.mp m).1).2 (mem_filter.mpr ⟨sub m,two i m,g⟩)
  have pick (i : Fin n) : ∃ e, i ∈ D → line36 e (V i) := by
    by_cases h : i ∈ D
    · obtain ⟨y,e,g,_⟩ := pair1092 _ (two i h)
      exact ⟨e,fun _ => ⟨y,g⟩⟩
    exact ⟨0,fun c => (h c).elim⟩
  choose e gaps using pick
  have net := networkOf1114 V budget A t stage w ok x d line no D sub two ord touch e gaps L eq
  obtain ⟨Z,zd,h,loc,pop,b⟩ := popular1121 net (4*L+14)
  have cap := room1122 V A stage.1 w Z (zd.trans dq) h
  have total : Q.card+r=p := count1122 V A
  let U := ∑ i, extra953 (V i).card
  let F := reserve1119 A (fun i => shift (V i) (w i)) Z h
  change F.card+Z.card ≤ B+2*Q.card at cap
  have sq : E ⊆ Q := fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1
  have dis : Disjoint E D := disjoint_right.mpr fun _ m => (mem_sdiff.mp m).2
  have mass : (used981 V A w).card ≤ B+2*Q.card := by
    have q := room1122 V A stage.1 w ∅ (empty_subset _) h
    simpa [used981,reserve1119,B,Q] using q
  have data := dataOf1147 V budget A t stage w ok x d line ex ordinary no L U eq rfl
  change 3*p < 25*E.card at high
  have ep : E.Nonempty := card_pos.mp (by omega)
  apply no
  refine finish1173 (E:=E) (D:=D) (W:=Fᶜ) (L:=L) (U:=U) (I:=I.card) (N:=p) (r:=r) (u:=D.card-Z.card)
    ⟨even,stage,ok,ordinary,eq,data,?_,dq,sq,ord,pos,by omega,part,?_,?_,?_⟩ ep
  · intro _
    refine prepare1167 V A t w ok stage.2.2.1 d ⟨x,line⟩ D sub e gaps L net Z zd h loc pop E sq dis ?_
    intro i m
    exact Nat.pos_of_ne_zero fun g => (mem_sdiff.mp (mem_filter.mp m).1).2
      (mem_filter.mpr ⟨(mem_filter.mp (sq m)).1,(mem_filter.mp (sq m)).2,g⟩)
  · rw [card_compl,Fintype.card_fin];unfold U;omega
  · have := card_le_card zd
    rw [card_compl,Fintype.card_fin];unfold U;omega
  intro a
  exact limit1173 _ _ _ _ (by omega : 0 < D.card) a b
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

theorem horizontal1174 : horizontal955 n := finish1140 mixed1173
end Gap

open OMA.S_mo_271115 Gap Finset
theorem mo271115_sol_h2 : OMA.R_mo_271115_R2.H2 := by
  intro n _ _ inst R _ size bounds
  let A := univ.filter fun i => 2 ≤ (R i).card
  have full : A ∪ (univ \ A) = univ := by ext; simp
  have p := extend_small R A (univ \ A) (by
    intro i hi
    have hh := (mem_sdiff.mp hi).2
    simp only [A,mem_filter,mem_univ,true_and,not_le] at hh
    exact Nat.le_of_lt_succ hh) (by rw [full,size,Fintype.card_fin])
    (horizontal1174 R size bounds)
  rw [full] at p
  exact p

end OMAWrap_H2

-- === H3 (proofs/mo-271115.R2.H3.lean) ===
section OMAWrap_H3
-- Credit: @vavo
-- uses note #2399420
-- Credit: @Katsurado
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9fa07382e7954b857d44d75f0b2a760ceaa5d81e/proofs/mo-271115.R8.H3.lean

/-! Common striped targets for the toroidal-board diameter proof. Credit: @Katsurado

The proof uses the cell, move, balance and step definitions from the project statement. -/

namespace ToroidalAverage
open Equiv Finset

abbrev P (n : ℕ) := Perm (Fin n)
abbrev place {n} (y : Fin (n+1)) (f : P n) : P (n+1) := Perm.decomposeFin.symm (y,f)

/-- Count the steps in which a new vertex is inserted as a singleton. -/
noncomputable def cuts : (n : ℕ) → P n → Nat
  | 0, _ => 0
  | n+1, f => cuts n (Perm.decomposeFin f).2 + if (Perm.decomposeFin f).1 = 0 then 1 else 0

private theorem cuts_place {n} (y : Fin (n+1)) (f : P n) :
    cuts (n+1) (place y f) = cuts n f + if y=0 then 1 else 0 := by simp [cuts,place]

theorem total_cuts (n : ℕ) :
    (∑ f : P n, (cuts n f : ℚ)) = (Fintype.card (P n) : ℚ) * harmonic n := by
  classical
  induction n with
  | zero => simp [cuts]
  | succ n ih =>
    have enum : (∑ f : P (n+1), (cuts (n+1) f : ℚ)) =
        ∑ y : Fin (n+1), ∑ f : P n, (cuts (n+1) (place y f) : ℚ) := by
      rw [← Perm.decomposeFin.symm.sum_comp (fun f : P (n+1) => (cuts (n+1) f : ℚ))]
      exact Fintype.sum_prod_type _
    rw [enum]
    simp_rw [cuts_place, Nat.cast_add]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ih, Fintype.card_fin,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [harmonic_succ]
    simp only [P, Fintype.card_perm, Fintype.card_fin,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one]
    field_simp

/-- The canonical rotation expressed using a labeling of the vertices. -/
def full {n} (g : P n) : Prop :=
  ∃ e : P n, ∀ x, e (g x) = finRotate n (e x)

theorem relabel {n} (e f g : P n) (h : ∀ x, e (f x)=g (e x))
    (y x : Fin (n+1)) :
    place 0 e (place y f x) = place (place 0 e y) g (place 0 e x) := by
  induction x using Fin.cases with
  | zero => simp
  | succ x =>
    rw [Perm.decomposeFin_symm_apply_succ, (place 0 e).injective.map_swap]
    simp [place, h]

theorem insert_full {n} [NeZero n] (y : Fin n) (f : P n) (hf : full f) :
    full (place y.succ f) := by
  obtain ⟨e,he⟩ := hf
  let k := e.trans (Equiv.subRight (e y))
  have good (x) : k (f x)=finRotate n (k x) := by
    change e (f x)-e y=finRotate n (e x-e y)
    rw [he,finRotate_apply,finRotate_apply]
    abel
  have ky : k y=0 := sub_self _
  refine ⟨place 0 k, fun x => ?_⟩
  rw [relabel k f _ good y.succ x]
  have dest : place 0 k y.succ = 1 := by simp [place, ky]
  rw [dest, finRotate_succ_eq_decomposeFin]

private theorem approximate {n : ℕ} (f : P (n+1)) :
    ∃ (g : P (n+1)) (B : Finset (Fin (n+1))), full g ∧ B.Nonempty ∧
      B.card ≤ cuts (n+1) f ∧ ∀ x ∉ B, g x = f x := by
  classical
  induction n with
  | zero =>
    refine ⟨f, {0}, ⟨1, fun x => Fin.ext (by omega)⟩, singleton_nonempty _, ?_, ?_⟩
    · have z : (Perm.decomposeFin f).1=0 := Subsingleton.elim _ _
      simp [cuts,z]
    · intros; rfl
  | succ n ih =>
    obtain ⟨⟨p,t⟩,rfl⟩ := Perm.decomposeFin.symm.surjective f
    obtain ⟨g,B,hg,hn,hc,agrees⟩ := ih t
    let C := B.image Fin.succ
    have cs : C.card=B.card := card_image_of_injective _ (Fin.succ_injective _)
    have cne : C.Nonempty := hn.image _
    have zero : 0 ∉ C := by simp [C]
    induction p using Fin.cases with
    | zero =>
      obtain ⟨a,ha⟩ := hn
      refine ⟨place (g a).succ g, insert 0 C, insert_full _ _ hg, insert_nonempty _ _, ?_, ?_⟩
      · simpa [card_insert_of_notMem zero,cs,cuts_place] using Nat.add_le_add_right hc 1
      · intro x
        induction x using Fin.cases with
        | zero => simp
        | succ x =>
          intro outside
          have old : x ∉ B := fun hx => outside (mem_insert_of_mem (mem_image_of_mem _ hx))
          have diff : (g x).succ ≠ (g a).succ := fun eq => old (g.injective (Fin.succ_injective _ eq) ▸ ha)
          simp only [Perm.decomposeFin_symm_apply_succ,Equiv.swap_self,Equiv.refl_apply]
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) diff, agrees x old]
    | succ y =>
      refine ⟨place y.succ g, C, insert_full _ _ hg, cne, ?_, ?_⟩
      · simpa only [cs,cuts_place,if_neg (Fin.succ_ne_zero _),Nat.add_zero] using hc
      · intro x
        induction x using Fin.cases with
        | zero => simp [place]
        | succ x =>
          intro outside
          have old : x ∉ B := fun hx => outside (mem_image_of_mem _ hx)
          simp only [Perm.decomposeFin_symm_apply_succ,agrees x old]

/-- The same relabeling works for every given list of target permutations. -/
private theorem common {n} {I : Type*} [Fintype I] (f : I → P n) :
    ∃ rho : P n, (∑ i : I, (cuts n (rho * f i) : ℚ)) ≤ (Fintype.card I : ℚ)*harmonic n := by
  classical
  have slice (i : I) : (∑ rho : P n, (cuts n (rho*f i) : ℚ)) =
      (Fintype.card (P n) : ℚ) * harmonic n :=
    (Equiv.sum_comp (Equiv.mulRight (f i)) (fun s => (cuts n s : ℚ))).trans (total_cuts n)
  have total : (∑ rho : P n, ∑ i : I, (cuts n (rho*f i) : ℚ)) =
      (Fintype.card (P n) : ℚ) * ((Fintype.card I : ℚ)* harmonic n) := by
    rw [sum_comm]
    simp_rw [slice]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    ring
  by_contra! bad
  have gt := Finset.sum_lt_sum_of_nonempty (univ_nonempty (α:=P n)) (fun rho _ => bad rho)
  rw [sum_const,card_univ,nsmul_eq_mul,total] at gt
  exact (lt_irrefl _) gt

/-- Simultaneously approximate a family of desired row permutations by full rotations.
The average total error bound is exact as an upper bound before rounding. -/
theorem near_rotations {n : ℕ} {I : Type*} [Fintype I] (f : I → P (n+1)) :
    ∃ (rho : P (n+1)) (e : I → P (n+1)),
      (∑ i : I, (((univ : Finset (Fin (n+1))).filter
        (fun x => e i (rho (f i x)) ≠ finRotate (n+1) (e i x))).card : ℚ)) ≤
        (Fintype.card I : ℚ)*harmonic (n+1) := by
  classical
  obtain ⟨rho, h⟩ := common f
  have one (i : I) := approximate (rho * f i)
  choose g B fullg _ sizes good using one
  choose e relabels using fullg
  refine ⟨rho,e,(sum_le_sum (fun i _ => ?_)).trans h⟩
  apply Nat.cast_le.mpr
  apply (card_le_card ?_).trans (sizes i)
  intro x hx
  by_contra out
  apply (mem_filter.mp hx).2
  simpa only [good i x out,Perm.mul_apply] using relabels i x

end ToroidalAverage

namespace ToroidalRainbow
open Finset Equiv
variable {E R : Type*} [DecidableEq E] [DecidableEq R] [Fintype R]

private def fiber (s : Finset E) (a : E → R) (r : R) := s.filter (fun e => a e = r)

omit [DecidableEq E] in
private theorem matching (s : Finset E) (row color : E → R) {k : ℕ}
    (rows : ∀ r, (fiber s row r).card = k+1) (colors : ∀ c, (fiber s color c).card = k+1) :
    ∃ (g : R → E) (f : Perm R), ∀ r, g r ∈ s ∧ row (g r) = r ∧ color (g r) = f r := by
  classical
  let nbr := fun r => (fiber s row r).image color
  have hall (X : Finset R) : X.card ≤ (X.biUnion nbr).card := by
    let Y := X.biUnion nbr
    have subset : s.filter (fun p => row p ∈ X) ⊆ s.filter (fun p => color p ∈ Y) := by
      intro p hp
      obtain ⟨p_in,r_in⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨p_in,mem_biUnion.mpr ⟨row p,r_in,
        mem_image_of_mem color (mem_filter.mpr ⟨p_in,rfl⟩)⟩⟩
    have count := card_le_card subset
    rw [← sum_card_fiberwise_eq_card_filter s X row, ← sum_card_fiberwise_eq_card_filter s Y color] at count
    change (∑ r ∈ X, (fiber s row r).card) ≤ ∑ c ∈ Y, (fiber s color c).card at count
    simp only [rows, colors, sum_const,nsmul_eq_mul] at count
    exact Nat.le_of_mul_le_mul_right count (by omega)
  obtain ⟨f,hf,inside⟩ := (all_card_le_biUnion_card_iff_existsInjective' nbr).mp hall
  have pins (r : R) : ∃ p ∈ s, row p=r ∧ color p=f r := by
    obtain ⟨p,inRow,col⟩ := mem_image.mp (inside r)
    exact ⟨p,(mem_filter.mp inRow).1,(mem_filter.mp inRow).2,col⟩
  choose g belong hitR hitC using pins
  exact ⟨g,Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,
    fun r => ⟨belong r,hitR r,hitC r⟩⟩

private theorem drop_card (s : Finset E) (g : R → E) (belongs : ∀ r, g r ∈ s)
    (a : E → R) (f : Perm R) (labels : ∀ r, a (g r) = f r) (y : R) :
    (fiber (s \ (univ.image g)) a y).card = (fiber s a y).card - 1 := by
  classical
  let p := g (f.symm y)
  have ay : a p=y := (labels _).trans (f.apply_symm_apply y)
  have eq : fiber (s \ univ.image g) a y = (fiber s a y).erase p := by
    ext x
    simp only [fiber,mem_filter,mem_sdiff,mem_erase]
    constructor
    · rintro ⟨⟨hx,out⟩,hy⟩
      exact ⟨fun h => out (h ▸ mem_image_of_mem g (mem_univ (f.symm y))),hx,hy⟩
    · rintro ⟨ne,hx,hy⟩
      refine ⟨⟨hx,?_⟩,hy⟩
      rintro hin
      obtain ⟨r,_,hr⟩ := mem_image.mp hin
      have fr : f r=y := (labels r).symm.trans (hr ▸ hy)
      exact ne (hr.symm.trans (congrArg g (f.injective (fr.trans (f.apply_symm_apply y).symm))))
  rw [eq]
  exact card_erase_of_mem (mem_filter.mpr ⟨belongs _,ay⟩)

private theorem partition (k : ℕ) (s : Finset E) (row color : E → R)
    (rows : ∀ r, (fiber s row r).card = k) (colors : ∀ c, (fiber s color c).card = k) :
    ∃ (p : Fin k → R → E) (f : Fin k → Perm R),
      (∀ i r, p i r ∈ s ∧ row (p i r)=r ∧ color (p i r)=f i r) ∧
      ∀ r, Function.Injective (fun i => p i r) := by
  classical
  induction k generalizing s with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun i => i.elim0,fun _ i => i.elim0⟩
  | succ k ih =>
    obtain ⟨g,f,hg⟩ := matching s row color rows colors
    let t := s \ univ.image g
    have belongs := fun r => (hg r).1
    have rt (r) : (fiber t row r).card = k := by
      rw [drop_card s g belongs row (Equiv.refl _) (fun j => (hg j).2.1),rows]
      rfl
    have ct (c) : (fiber t color c).card = k := by
      rw [drop_card s g belongs color f (fun j => (hg j).2.2),colors]
      rfl
    obtain ⟨rest,perms,hr,distinct⟩ := ih t rt ct
    refine ⟨Fin.cons g rest, Fin.cons f perms, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hg
      | succ i =>
        intro r
        simpa using And.intro (mem_sdiff.mp (hr i r).1).1 (hr i r).2
    · intro r
      have neq (i) : rest i r ≠ g r := fun h =>
        (mem_sdiff.mp (hr i r).1).2 (h ▸ mem_image_of_mem g (mem_univ r))
      intro i j
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => intro; rfl
        | succ j => exact fun eq => ((neq j) eq.symm).elim
      | succ i =>
        induction j using Fin.cases with
        | zero => exact fun eq => ((neq i) eq).elim
        | succ j => exact fun eq => congrArg Fin.succ (distinct r eq)

/-- Each row's column slots are a permutation of all indices, and each index sees every color. -/
theorem board {n : ℕ} (A : Fin n × Fin n → Fin n)
    (balanced : ∀ c, ((univ : Finset (Fin n × Fin n)).filter (fun p => A p=c)).card=n) :
    ∃ (slot : Fin n → Perm (Fin n)) (colors : Fin n → Perm (Fin n)),
      ∀ i r, A (r, slot r i) = colors i r := by
  classical
  have row (r : Fin n) : (fiber (univ : Finset (Fin n × Fin n)) Prod.fst r).card = n := by
    have eq : fiber (univ : Finset (Fin n × Fin n)) Prod.fst r =
        (univ : Finset (Fin n)).image (fun c => (r,c)) := by ext p; simp [fiber]; aesop
    rw [eq,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),card_univ,Fintype.card_fin]
  obtain ⟨p,f,hp,distinct⟩ := partition n univ Prod.fst A row balanced
  have inj (r : Fin n) : Function.Injective (fun i => (p i r).2) := by
    intro i j e
    apply distinct r
    exact Prod.ext ((hp i r).2.1.trans (hp j r).2.1.symm) e
  refine ⟨fun r => Equiv.ofBijective _ ⟨inj r,Finite.surjective_of_injective (inj r)⟩,f,?_⟩
  intro i r
  change A (r,(p i r).2)=f i r
  conv_lhs => arg 1; arg 1; rw [← (hp i r).2.1]
  exact (hp i r).2.2

end ToroidalRainbow

namespace ToroidalShuffle

open OMA.S_mo_271115

variable {n : ℕ} [NeZero n]

def rowPerm (s : Shifts n) : Equiv.Perm (Cell n) where
  toFun := shiftRows s
  invFun := shiftRows (-s)
  left_inv := by rintro ⟨r, c⟩; simp [shiftRows]
  right_inv := by rintro ⟨r, c⟩; simp [shiftRows]

def colPerm (s : Shifts n) : Equiv.Perm (Cell n) where
  toFun := shiftColumns s
  invFun := shiftColumns (-s)
  left_inv := by rintro ⟨r, c⟩; simp [shiftColumns]
  right_inv := by rintro ⟨r, c⟩; simp [shiftColumns]

def align (c : Shifts n) (e : Equiv.Perm (Fin n)) : Equiv.Perm (Cell n) :=
  (rowPerm (fun r => e r - c r)).trans (colPerm (fun j => -e.symm j))

theorem align_on (c : Shifts n) (e : Equiv.Perm (Fin n)) (r : Fin n) :
    align c e (r, c r) = (0, e r) := by
  simp [align, rowPerm, colPerm, shiftRows, shiftColumns]

theorem align_off (c : Shifts n) (e : Equiv.Perm (Fin n)) (p : Cell n)
    (h : p.2 ≠ c p.1) : (align c e p).1 ≠ 0 := by
  intro hz
  let r := e.symm (align c e p).2
  have heq : align c e p = align c e (r, c r) := by
    rw [align_on]
    exact Prod.ext hz (by simp [r])
  have hp := (align c e).injective heq
  exact h (by rw [hp])

def cycleMoves (c : Shifts n) (e : Equiv.Perm (Fin n)) :
    List (Sum (Shifts n) (Shifts n)) :=
  let h : Shifts n := fun r => e r - c r
  let v : Shifts n := fun j => -e.symm j
  [.inl h, .inr v, .inl (fun r => if r = 0 then 1 else 0), .inr (-v), .inl (-h)]

theorem cycleMoves_length (c : Shifts n) (e : Equiv.Perm (Fin n)) :
    (cycleMoves c e).length = 5 := rfl

theorem cycleMoves_apply (c : Shifts n) (e : Equiv.Perm (Fin n)) (p : Cell n) :
    (cycleMoves c e).foldl advance p =
      if p.2 = c p.1 then
        let r := e.symm (e p.1 + 1)
        (r, c r)
      else p := by
  change (align c e).symm
    (shiftRows (fun r => if r = 0 then 1 else 0) (align c e p)) = _
  by_cases h : p.2 = c p.1
  · rcases p with ⟨r, j⟩
    change j = c r at h
    subst j
    simp only [ite_true, align_on, shiftRows]
    apply (align c e).injective
    simp [align_on]
  · rw [if_neg h]
    have hoff := align_off c e p h
    have same : shiftRows (fun r => if r = 0 then 1 else 0) (align c e p) = align c e p := by
      apply Prod.ext
      · rfl
      · simp [shiftRows, hoff]
    rw [same, Equiv.symm_apply_apply]

end ToroidalShuffle

namespace ToroidalShuffle
open OMA.S_mo_271115 Equiv
variable {n : ℕ} [NeZero n]

abbrev Move (n : ℕ) := Sum (Shifts n) (Shifts n)
abbrev Chain (n : ℕ) := List (Move n) × Shifts n

private def run (z : Chain n) : List (Move n) := z.1 ++ [.inl z.2]

private def addCycle (z : Chain n) (c : Shifts n) (e : Perm (Fin n)) : Chain n :=
  let h : Shifts n := fun r => e r - c r
  let v : Shifts n := fun j => -e.symm j
  (z.1 ++ [.inl (z.2+h),.inr v,.inl (fun r => if r=0 then 1 else 0),.inr (-v)],-h)

private theorem addCycle_apply (z : Chain n) (c : Shifts n) (e : Perm (Fin n)) (p : Cell n) :
    (run (addCycle z c e)).foldl advance p =
      (cycleMoves c e).foldl advance ((run z).foldl advance p) := by
  have merge (a b : Shifts n) (q : Cell n) :
      advance q (.inl (a+b)) = advance (advance q (.inl a)) (.inl b) := by
    rcases q with ⟨r,c⟩
    simp [advance,shiftRows,add_assoc]
  simp only [run,addCycle,cycleMoves,List.foldl_append,List.foldl_cons,List.foldl_nil,merge]

private def assemble (c : Fin n → Shifts n) (e : Fin n → Perm (Fin n)) : List (Fin n) → Chain n
  | [] => ([],0)
  | i :: rest => addCycle (assemble c e rest) (c i) (e i)

private theorem core_length (c : Fin n → Shifts n) (e : Fin n → Perm (Fin n)) (ids : List (Fin n)) :
    (assemble c e ids).1.length = 4*ids.length := by
  induction ids with
  | nil => rfl
  | cons i rest ih => simp [assemble,addCycle,ih,Nat.mul_add]

def rotation (e : Perm (Fin n)) := (e.trans (finRotate n)).trans e.symm

private theorem rotation_apply (e : Perm (Fin n)) (x : Fin n) :
    rotation e x = e.symm (e x+1) := by simp [rotation,finRotate_apply]

private theorem assembled_apply (slot : Fin n → Perm (Fin n)) (e : Fin n → Perm (Fin n))
    (ids : List (Fin n)) (nd : ids.Nodup) (i r : Fin n) :
    (run (assemble (fun j r => slot r j) e ids)).foldl advance (r,slot r i) =
      if i ∈ ids then (rotation (e i) r,slot (rotation (e i) r) i) else (r,slot r i) := by
  induction ids with
  | nil => simp [run,assemble,advance,shiftRows]
  | cons j rest ih =>
    obtain ⟨new,restnd⟩ := List.nodup_cons.mp nd
    rw [assemble,addCycle_apply,ih restnd,cycleMoves_apply]
    by_cases same : i=j
    · subst j
      simp [new,rotation_apply]
    · by_cases already : i ∈ rest
      · simp [same,already]
      · simp [same,already]

/-- Exactly 4n+1 half-moves implement a specified rotation on each row transversal. -/
theorem all_rotations (slot : Fin n → Perm (Fin n)) (e : Fin n → Perm (Fin n)) :
    ∃ path : List (Move n), path.length = 4*n+1 ∧ ∀ i r,
      path.foldl advance (r,slot r i) = (rotation (e i) r,slot (rotation (e i) r) i) := by
  let ids := (Finset.univ : Finset (Fin n)).toList
  refine ⟨run (assemble (fun j r => slot r j) e ids), ?_, ?_⟩
  · simp [run,core_length,ids]
  · intro i r
    simpa [ids] using assembled_apply slot e ids Finset.univ.nodup_toList i r

end ToroidalShuffle

namespace ToroidalShuffle
open OMA.S_mo_271115 Finset Equiv
variable {n : ℕ} [NeZero n]

private def landing (slot e : Fin n → Perm (Fin n)) : (Fin n × Fin n) ≃ Cell n where
  toFun p := let r := rotation (e p.1) p.2; (r,slot r p.1)
  invFun p := let i := (slot p.1).symm p.2; (i,(rotation (e i)).symm p.1)
  left_inv := by rintro ⟨i,r⟩; simp
  right_inv := by rintro ⟨r,c⟩; simp

private def afterBoard (slot f e : Fin n → Perm (Fin n)) (p : Cell n) : Fin n :=
  let x := (landing slot e).symm p
  f x.1 x.2

omit [NeZero n] in
private theorem landed (slot f e : Fin n → Perm (Fin n)) (x : Fin n × Fin n) :
    afterBoard slot f e (landing slot e x) = f x.1 x.2 := by simp [afterBoard]

private theorem endpoint (A : Cell n → Fin n) (slot f e : Fin n → Perm (Fin n))
    (color : ∀ i r, A (r,slot r i)=f i r) :
    ∃ path : List (Move n), path.length=4*n+1 ∧
      ∀ p, afterBoard slot f e (path.foldl advance p)=A p := by
  obtain ⟨path,len,acts⟩ := all_rotations slot e
  refine ⟨path,len,?_⟩
  rintro ⟨r,c⟩
  obtain ⟨i,rfl⟩ := (slot r).surjective c
  rw [acts]
  exact (landed slot f e (i,r)).trans (color i r).symm

private def wrong (rho : Perm (Fin n)) (A : Cell n → Fin n) :=
  univ.filter (fun p : Cell n => rho (A p) ≠ p.1)

omit [NeZero n] in
private theorem wrong_count (slot f e : Fin n → Perm (Fin n)) (rho : Perm (Fin n)) :
    (wrong rho (afterBoard slot f e)).card =
      ∑ i, ((univ : Finset (Fin n)).filter
        (fun x => e i (rho (f i x)) ≠ finRotate n (e i x))).card := by
  classical
  simp only [wrong,Finset.card_filter]
  rw [← (landing slot e).sum_comp (fun p : Cell n =>
    if rho (afterBoard slot f e p) ≠ p.1 then (1:Nat) else 0), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro r _
  rw [landed]
  change (if rho (f i r) ≠ (e i).symm (finRotate n (e i r)) then 1 else 0) = _
  have iff : rho (f i r) = (e i).symm (finRotate n (e i r)) ↔
      e i (rho (f i r)) = finRotate n (e i r) := by
    constructor
    · intro eq; rw [eq,Equiv.apply_symm_apply]
    · intro eq; exact (e i).injective (eq.trans ((e i).apply_symm_apply _).symm)
  exact if_congr (not_congr iff) rfl rfl

omit [NeZero n] in
private theorem mismatch_le (rho : Perm (Fin n)) (A B : Cell n → Fin n) :
    ((univ : Finset (Cell n)).filter (fun p => A p ≠ B p)).card ≤
      (wrong rho A).card + (wrong rho B).card := by
  apply (card_le_card (t:=wrong rho A ∪ wrong rho B) ?_).trans (card_union_le _ _)
  intro p hp
  have different := (mem_filter.mp hp).2
  by_cases h : rho (A p)=p.1
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun eq =>
      different (rho.injective (h.trans eq.symm))⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)

set_option maxHeartbeats 1000000 in
/-- The two five-move constructions, with all boundary merges, leave at most 2nH_n
differing cells. The paths act on the original row and column shifts. -/
theorem near_stripes {k : ℕ} (A B : Cell (k+1) → Fin (k+1)) (ha : balanced A) (hb : balanced B) :
    ∃ (left right : List (Move (k+1))) (A' B' : Cell (k+1) → Fin (k+1)),
      left.length=4*(k+1)+1 ∧ right.length=4*(k+1)+1 ∧
      (∀ p, A' (left.foldl advance p)=A p) ∧ (∀ p, B' (right.foldl advance p)=B p) ∧
      ((((univ : Finset (Cell (k+1))).filter (fun p => A' p ≠ B' p)).card : ℚ) ≤
        2*((k+1:Nat):ℚ)*harmonic (k+1)) := by
  classical
  obtain ⟨s₀,f₀,h₀⟩ := ToroidalRainbow.board A ha
  obtain ⟨s₁,f₁,h₁⟩ := ToroidalRainbow.board B hb
  let f (x : Bool × Fin (k+1)) := if x.1 then f₁ x.2 else f₀ x.2
  obtain ⟨rho,e,total⟩ := ToroidalAverage.near_rotations f
  let e₀ := fun i => e (false,i)
  let e₁ := fun i => e (true,i)
  obtain ⟨left,ll,la⟩ := endpoint A s₀ f₀ e₀ h₀
  obtain ⟨right,rl,ra⟩ := endpoint B s₁ f₁ e₁ h₁
  refine ⟨left,right,afterBoard s₀ f₀ e₀, afterBoard s₁ f₁ e₁,ll,rl,la,ra,?_⟩
  have count := mismatch_le rho (afterBoard s₀ f₀ e₀) (afterBoard s₁ f₁ e₁)
  apply (Nat.cast_le (α:=ℚ).mpr count).trans
  simp only [Nat.cast_add,wrong_count,Nat.cast_sum]
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at total
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at total
  conv_lhs => rw [add_comm]
  simpa only [f,Bool.false_eq_true,if_false,if_true,e₀,e₁,Nat.cast_add] using total

end ToroidalShuffle

namespace ToroidalFactors
open Finset Equiv
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

/-- At most one image exits a selected set of any prescribed size. -/
private theorem frontier (s : Perm X) (k : ℕ) (hk : k ≤ s.support.card) :
    ∃ (T : Finset X) (z : X), T ⊆ s.support ∧ T.card=k ∧
      ∀ x ∈ T, s x ∈ insert z T := by
  classical
  induction k with
  | zero => exact ⟨∅,Classical.arbitrary X,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨T,z,subset,card,edge⟩ := ih (by omega)
    have available : ∃ a ∈ s.support, a ∉ T := exists_mem_notMem_of_card_lt_card (by omega)
    obtain ⟨a,ha,fresh,old⟩ : ∃ a ∈ s.support, a ∉ T ∧ ∀ x ∈ T, s x ∈ insert a T := by
      by_cases outside : z ∈ s.support ∧ z ∉ T
      · exact ⟨z,outside.1,outside.2,edge⟩
      obtain ⟨a,ha,hf⟩ := available
      refine ⟨a,ha,hf,fun x hx => ?_⟩
      obtain eq | inside := mem_insert.mp (edge x hx)
      · have hz : z ∈ s.support := eq ▸ s.apply_mem_support.mpr (subset hx)
        exact mem_insert_of_mem (eq ▸ (by by_contra notin; exact outside ⟨hz,notin⟩ : z ∈ T))
      · exact mem_insert_of_mem inside
    refine ⟨insert a T,s a,insert_subset ha subset,by simp [fresh,card],?_⟩
    intro x hx
    obtain rfl | inside := mem_insert.mp hx
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (old x inside)

omit [Nonempty X] in
private theorem extend_on (s : Perm X) (T U : Finset X) (tu : T ⊆ U)
    (img : ∀ x ∈ T, s x ∈ U) :
    ∃ h : Perm X, h.support ⊆ U ∧ ∀ x ∈ T, h x = s x := by
  classical
  let points := (univ : Finset U).filter (fun i => i.val ∈ T)
  have maps : points.image (fun i : U => s i.val) ⊆ U := by
    rintro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact img _ (mem_filter.mp hx).2
  have inj : Set.InjOn (fun i : U => s i.val) points := by
    intro x _ y _ eq
    exact Subtype.ext (s.injective eq)
  obtain ⟨g,hg⟩ := Finset.exists_equiv_extend_of_card_eq (Fintype.card_coe U) maps inj
  let h := Perm.ofSubtype g
  refine ⟨h, ?_, ?_⟩
  · intro x hx
    by_contra out
    exact (Perm.mem_support.mp hx) (Perm.ofSubtype_apply_of_not_mem _ out)
  · intro x hx
    have xu := tu hx
    simpa only [h,Perm.ofSubtype_apply_of_mem _ xu] using
      hg (⟨x,xu⟩ : U) (mem_filter.mpr ⟨mem_univ _,hx⟩)

private theorem cut (s : Perm X) (k : ℕ) (hk : k ≤ s.support.card) :
    ∃ h : Perm X, h.support.card ≤ k+1 ∧ (h⁻¹*s).support.card + k ≤ s.support.card := by
  classical
  obtain ⟨T,z,subset,card,edge⟩ := frontier s k hk
  let U := (insert z T) ∩ s.support
  have tu : T ⊆ U := fun x hx => mem_inter.mpr ⟨mem_insert_of_mem hx,subset hx⟩
  have img (x) (hx : x∈T) : s x ∈ U := mem_inter.mpr ⟨edge x hx, s.apply_mem_support.mpr (subset hx)⟩
  obtain ⟨h,hs,agree⟩ := extend_on s T U tu img
  have small : U.card ≤ k+1 :=
    (card_le_card (show U ⊆ insert z T from inter_subset_left)).trans ((card_insert_le _ _).trans_eq (by rw [card]))
  refine ⟨h,(card_le_card hs).trans small,?_⟩
  have rem : (h⁻¹*s).support ⊆ s.support \ T := by
    intro x hx
    have moved := Perm.mem_support.mp hx
    change h.symm (s x) ≠ x at moved
    refine mem_sdiff.mpr ⟨?_,fun ht => moved (by rw [← agree x ht,h.symm_apply_apply])⟩
    by_contra out
    have sh : s x=x := Perm.notMem_support.mp out
    have hOut : x ∉ h.support := fun mem => out (mem_inter.mp (hs mem)).2
    have fixed := Perm.notMem_support.mp hOut
    exact moved (by rw [sh]; exact h.injective ((h.apply_symm_apply x).trans fixed.symm))
  have bound := card_le_card rem
  have diff := card_sdiff_add_card_eq_card subset
  omega

/-- A permutation moving at most b*w points is a product of at most b factors,
each moving at most w+1 points. The list product uses ordinary group multiplication. -/
theorem factor_batches (b w : Nat) (s : Perm X) (capacity : s.support.card ≤ b*w) :
    ∃ L : List (Perm X), L.prod=s ∧ L.length ≤ b ∧ ∀ h ∈ L, h.support.card ≤ w+1 := by
  classical
  induction b generalizing s with
  | zero =>
    have zero : s.support=∅ := card_eq_zero.mp (by omega)
    have id : s=1 := by ext x; exact Perm.notMem_support.mp (by simp [zero])
    exact ⟨[],by simpa using id.symm,by simp,by simp⟩
  | succ b ih =>
    by_cases small : s.support.card ≤ w
    · exact ⟨[s],by simp,by simp,by simpa using (show s.support.card ≤ w+1 by omega)⟩
    obtain ⟨h,hs,rem⟩ := cut s w (by omega)
    rw [Nat.succ_mul] at capacity
    obtain ⟨L,prod,len,bounds⟩ := ih (h⁻¹*s) (by omega)
    refine ⟨h::L,by simp [prod],by simpa using len,?_⟩
    simpa only [List.mem_cons,forall_eq_or_imp] using And.intro hs bounds

omit [Nonempty X] in
/-- Equal color counts give a transporting permutation fixing every already-correct cell. -/
theorem match_colors {C : Type*} [DecidableEq C] (A B : X → C)
    (counts : ∀ c, (univ.filter (fun x => A x=c)).card = (univ.filter (fun x => B x=c)).card) :
    ∃ s : Perm X, (∀ x, B (s x)=A x) ∧ s.support ⊆ univ.filter (fun x => A x ≠ B x) := by
  classical
  let source := fun c => univ.filter (fun x => A x=c)
  let target := fun c => univ.filter (fun x => B x=c)
  have fiber (c) : ∃ g : source c ≃ target c, ∀ x : source c,
      A x.val=B x.val → (g x).val=x.val := by
    let fixed := (univ : Finset (source c)).filter (fun x => A x.val=B x.val)
    have subset : fixed.image Subtype.val ⊆ target c := by
      rintro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.symm.trans (mem_filter.mp x.property).2⟩
    obtain ⟨g,hg⟩ := exists_equiv_extend_of_card_eq ((Fintype.card_coe (source c)).trans (counts c))
      subset Subtype.val_injective.injOn
    exact ⟨g,fun x hx => hg x (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩
  choose g fixed using fiber
  let inside (x : X) : source (A x) := ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let image (x : X) := (g (A x) (inside x)).val
  have correct (x) : B (image x)=A x := (mem_filter.mp (g (A x) (inside x)).property).2
  have separate (c) (x y : source c) (eq : (g c x).val=(g c y).val) : x.val=y.val :=
    congrArg Subtype.val ((g c).injective (Subtype.ext eq))
  have inj : Function.Injective image := by
    intro x y eq
    have same := (correct x).symm.trans ((congrArg B eq).trans (correct y))
    let yy : source (A x) := ⟨y,mem_filter.mpr ⟨mem_univ _,same.symm⟩⟩
    have changeIndex {c d : C} (e : c=d) (u : source c) (v : source d) (a : u.val=v.val) :
        (g c u).val=(g d v).val := by
      subst d
      rw [show u=v from Subtype.ext a]
    have ey := changeIndex same yy (inside y) rfl
    exact separate (A x) (inside x) yy (eq.trans ey.symm)
  refine ⟨Equiv.ofBijective image ⟨inj,Finite.surjective_of_injective inj⟩, correct, ?_⟩
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun eq => (Perm.mem_support.mp hx) (fixed _ (inside x) eq)⟩

end ToroidalFactors

namespace ToroidalDiameter

def width (n : ℕ) := if n < 48 then 30 else (2*n+2)/3-2
def budget (n : ℕ) := (4*n-9)/12

private def running : ℕ → ℚ
  | 0 => 0
  | k+1 => running k + ((k+1:ℕ):ℚ)⁻¹

private theorem running_eq (n : ℕ) : running n = harmonic n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [running, harmonic_succ, ih]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem small : ∀ n : Fin 48, 35 ≤ n.val →
    2*(n.val : ℚ)*harmonic n.val ≤ (width n.val : ℚ)*(budget n.val : ℚ) := by
  simp_rw [← running_eq]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem base : ∀ k : Fin 3, 16 * harmonic (48+k.val) ≤ 5*15 := by
  simp_rw [← running_eq]
  decide +kernel

private theorem step (n : ℕ) (hn : 48 ≤ n) :
    16 * harmonic (n+3) ≤ 16 * harmonic n + 5 := by
  have single (t : ℕ) (ht : 48 ≤ t) : ((↑(t+1) : ℚ))⁻¹ ≤ 1/16 := by
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast (show 16 ≤ t+1 by omega)
  rw [harmonic_succ (n+2), harmonic_succ (n+1), harmonic_succ n]
  linarith [single n hn,single (n+1) (by omega),single (n+2) (by omega)]

private theorem harmonic_budget (n : ℕ) (hn : 48 ≤ n) :
    16*harmonic n ≤ 5 * (budget n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n < 51
    · let k : Fin 3 := ⟨n-48,by omega⟩
      have eq : 48+k.val=n := by dsimp [k]; omega
      have b : budget n=15 := by unfold budget; omega
      simpa only [eq,b,Nat.cast_ofNat] using (base k)
    · have first := ih (n-3) (by omega) (by omega)
      have more := step (n-3) (by omega)
      have eq : n-3+3=n := by omega
      rw [eq] at more
      have inc : budget n = budget (n-3)+1 := by unfold budget; omega
      rw [inc,Nat.cast_add,Nat.cast_one]
      linarith

/-- Even rounding to entire batches, the permitted number covers every error. -/
theorem enough_batches (n : ℕ) (hn : 35 ≤ n) :
    2*(n : ℚ)*harmonic n ≤ (width n : ℚ)*(budget n : ℚ) := by
  by_cases low : n < 48
  · exact small ⟨n,low⟩ hn
  · have hp : 48 ≤ n := by omega
    have w : 5*n ≤ 8*width n := by simp only [width, if_neg low]; omega
    have wq : (5:ℚ)*n ≤ 8*width n := by exact_mod_cast w
    have a := mul_le_mul_of_nonneg_left (harmonic_budget n hp) (Nat.cast_nonneg (α:=ℚ) n)
    have b := mul_le_mul_of_nonneg_right wq (Nat.cast_nonneg (α:=ℚ) (budget n))
    nlinarith only [a,b]

theorem total_moves (n batches : ℕ) (hn : 35 ≤ n) (h : batches ≤ budget n) :
    8*n+3+12*batches ≤ 12*n-6 := by
  unfold budget at h
  omega

end ToroidalDiameter

namespace ToroidalShuffle
open OMA.S_mo_271115 Equiv Finset
variable {n : ℕ} [NeZero n]

def action (m : Move n) : Perm (Cell n) := m.elim rowPerm colPerm

def travel : List (Move n) → Perm (Cell n)
  | [] => 1
  | m::ms => (action m).trans (travel ms)

theorem travel_apply (ms : List (Move n)) (p : Cell n) : travel ms p=ms.foldl advance p := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih => cases m <;> simp [travel,action,ih,rowPerm,colPerm,advance]

private def reverseMove : Move n → Move n
  | .inl h => .inl (-h)
  | Sum.inr v => Sum.inr (-v)

private def backwards : List (Move n) → List (Move n)
  | [] => []
  | m::ms => backwards ms ++ [reverseMove m]

omit [NeZero n] in
private theorem backwards_length (ms : List (Move n)) : (backwards ms).length=ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [backwards,ih]

private theorem travel_back (ms : List (Move n)) (p : Cell n) :
    ms.foldl advance ((backwards ms).foldl advance p)=p := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih =>
    have cancel (q : Cell n) : advance (advance q (reverseMove m)) m=q := by
      cases m <;> cases q <;> simp [advance,reverseMove,shiftRows,shiftColumns]
    simp [backwards,cancel,ih]

omit [NeZero n] in
theorem preserves_balance (a b : Cell n → Fin n) (h : balanced a) (f : Perm (Cell n))
    (moves : ∀ p, b (f p)=a p) : balanced b := by
  classical
  intro c
  calc
    _ = ∑ p : Cell n, if b (f p)=c then (1:Nat) else 0 := by
      rw [Finset.card_filter]
      exact (Equiv.sum_comp f _).symm
    _ = _ := by simpa only [moves,← Finset.card_filter] using h c

/-- Each small permutation on colors can be realized with vertical boundary moves
and at most eleven intervening moves. -/
def localSteps (n : ℕ) : Prop :=
  ∀ (a b : Cell n → Fin n), balanced a → ∀ s : Perm (Cell n),
    s.support.card ≤ ToroidalDiameter.width n + 1 → (∀ p, b (s p)=a p) →
    ∃ (v u : Shifts n) (middle : List (Move n)), middle.length ≤ 11 ∧
      ∀ p, b ((Sum.inr v :: (middle ++ [Sum.inr u])).foldl advance p) = a p

private theorem stacked (step : localSteps n) (L : List (Perm (Cell n)))
    (bounded : ∀ s ∈ L, s.support.card ≤ ToroidalDiameter.width n + 1)
    (a b : Cell n → Fin n) (ha : balanced a) (h : ∀ p, b (L.prod p)=a p) :
    ∃ (core : List (Move n)) (w : Shifts n), core.length ≤ 12*L.length ∧
      ∀ p, b ((core ++ [Sum.inr w]).foldl advance p)=a p := by
  classical
  induction L generalizing b with
  | nil =>
    refine ⟨[],0,by simp,?_⟩
    simpa [advance,shiftColumns] using h
  | cons s L ih =>
    let c (p : Cell n) := a (L.prod.symm p)
    have sends (p) : c (L.prod p)=a p := by simp [c]
    obtain ⟨core,w,lc,hc⟩ := ih (fun x hx => bounded x (List.mem_cons_of_mem _ hx)) c sends
    have target (p) : b (s p)=c p := by simpa [c] using h (L.prod.symm p)
    obtain ⟨v,u,mid,lm,hm⟩ := step c b (preserves_balance _ _ ha _ sends) s
      (bounded s (List.mem_cons_self)) target
    refine ⟨core ++ [Sum.inr (w+v)] ++ mid,u,?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · intro p
      have merge (q : Cell n) : advance q (Sum.inr (w+v)) = advance (advance q (Sum.inr w)) (Sum.inr v) := by
        cases q; simp [advance,shiftColumns,add_assoc]
      have hlast := hm ((core ++ [Sum.inr w]).foldl advance p)
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,merge] at hlast ⊢
      exact hlast.trans (by simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil] using hc p)

/-- All global routing and counting are discharged by this implication. -/
theorem diameter_of_local (hn : 35 ≤ n) (step : localSteps n) :
    diameterAtMost n (6*n-3) := by
  classical
  cases n with
  | zero => omega
  | succ k =>
    intro a b ha hb
    obtain ⟨left,right,a',b',ll,rl,la,rb,mis⟩ := near_stripes a b ha hb
    have ba := preserves_balance a a' ha (travel left) (by simpa [travel_apply] using la)
    have bb := preserves_balance b b' hb (travel right) (by simpa [travel_apply] using rb)
    obtain ⟨s,correct,subset⟩ := ToroidalFactors.match_colors a' b' (fun c => (ba c).trans (bb c).symm)
    let batches := ToroidalDiameter.budget (k+1)
    let w := ToroidalDiameter.width (k+1)
    have boundQ := (Nat.cast_le (α:=ℚ).mpr (card_le_card subset)).trans
      (mis.trans (ToroidalDiameter.enough_batches (k+1) hn))
    have cap : s.support.card ≤ batches*w := by
      dsimp [batches,w]; rw [Nat.mul_comm]; exact_mod_cast boundQ
    obtain ⟨L,prod,len,small⟩ := ToroidalFactors.factor_batches batches w s cap
    obtain ⟨core,u,ls,hs⟩ := stacked step L small a' b' ba (by simpa only [prod] using correct)
    refine ⟨left ++ (core ++ [Sum.inr u]) ++ backwards right, ?_, ?_⟩
    · have tot := ToroidalDiameter.total_moves (k+1) L.length hn len
      simp only [List.length_append,List.length_singleton,backwards_length,ll,rl]
      omega
    · intro p
      simp only [List.foldl_append]
      let x := (core ++ [Sum.inr u]).foldl advance (left.foldl advance p)
      have back := rb ((backwards right).foldl advance x)
      rw [travel_back] at back
      simpa only [x,List.foldl_append] using back.symm.trans ((hs (left.foldl advance p)).trans (la p))

end ToroidalShuffle

namespace ToroidalPartial
open Finset
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

-- A cell is written (column, row).
def height (v : K → K) (P : K × K) := P.2 + v P.1
def fiber (S : Finset (K × K)) (v : K → K) (y : K) :=
  S.filter (fun P => height v P = y)
def weight (S : Finset (K × K)) (v : K → K) :=
  ∑ y : K, (fiber S v y).card * ((fiber S v y).card - 1)

private theorem pair_bound (P Q : K × K) (hne : P ≠ Q) :
    Fintype.card K * ((univ : Finset (K → K)).filter (fun v => height v P = height v Q)).card
      ≤ Fintype.card (K → K) := by
  classical
  let T := (univ : Finset (K → K)).filter (fun v => height v P = height v Q)
  let encode : K × T → (K → K) := fun z => Function.update z.2.val P.1 z.1
  have inj : Function.Injective encode := by
    rintro ⟨x, v⟩ ⟨y, w⟩ h
    change Function.update v.val P.1 x = Function.update w.val P.1 y at h
    have hxy : x = y := by simpa using congrFun h P.1
    have hv := (mem_filter.mp v.property).2
    have hw := (mem_filter.mp w.property).2
    change P.2 + v.val P.1 = Q.2 + v.val Q.1 at hv
    change P.2 + w.val P.1 = Q.2 + w.val Q.1 at hw
    have different : Q.1 ≠ P.1 := by
      intro eq
      rw [eq] at hv
      exact hne (Prod.ext eq.symm (add_right_cancel hv))
    have agree (k : K) (hk : k ≠ P.1) : v.val k = w.val k := by
      simpa [Function.update_of_ne hk] using congrFun h k
    apply Prod.ext hxy
    apply Subtype.ext
    funext k
    by_cases hk : k = P.1
    · subst k
      exact add_left_cancel (hv.trans ((congrArg (fun z => Q.2 + z) (agree Q.1 different)).trans hw.symm))
    · exact agree k hk
  simpa only [Fintype.card_prod, Fintype.card_coe, T] using Fintype.card_le_of_injective encode inj

def across (S : Finset (K × K)) := S.offDiag.filter (fun e => e.1.1 ≠ e.2.1)

private theorem weight_le_clashes (S : Finset (K × K)) (v : K → K) :
    weight S v ≤ ((across S).filter (fun e => height v e.1 = height v e.2)).card := by
  classical
  let part := fun y => (fiber S v y).offDiag
  have dis : (↑(univ : Finset K) : Set K).PairwiseDisjoint part := by
    intro u _ z _ huz
    apply disjoint_left.mpr
    intro e he hf
    exact huz (((mem_filter.mp (mem_offDiag.mp he).1).2).symm.trans
      (mem_filter.mp (mem_offDiag.mp hf).1).2)
  have incl : univ.biUnion part ⊆ (across S).filter (fun e => height v e.1 = height v e.2) := by
    intro e he
    obtain ⟨y, _, hy⟩ := mem_biUnion.mp he
    obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp hy
    obtain ⟨p,ep⟩ := mem_filter.mp hp
    obtain ⟨q,eq⟩ := mem_filter.mp hq
    have equalRows := ep.trans eq.symm
    have different : e.1.1 ≠ e.2.1 := by
      intro ex
      unfold height at equalRows
      rw [ex] at equalRows
      exact ne (Prod.ext ex (add_right_cancel equalRows))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨p,q,ne⟩,different⟩, equalRows⟩
  have hc := card_le_card incl
  rw [card_biUnion dis] at hc
  simpa only [weight, part, offDiag_card, Nat.mul_sub, Nat.mul_one] using hc

/-- A vertical move with at most the average number of ordered row collisions. -/
theorem light_vertical (S : Finset (K × K)) :
    ∃ v : K → K, Fintype.card K * weight S v ≤ (across S).card := by
  classical
  let clash (v : K → K) (e : (K×K) × (K×K)) : Nat := if height v e.1 = height v e.2 then 1 else 0
  have pair (e) (he : e ∈ across S) :
      Fintype.card K * (∑ v : K → K, clash v e) ≤ Fintype.card (K→K) := by
    simpa only [clash, Finset.card_filter] using pair_bound e.1 e.2 (mem_offDiag.mp (mem_filter.mp he).1).2.2
  have point (v : K → K) : weight S v ≤ ∑ e ∈ across S, clash v e := by
    simpa only [clash, Finset.card_filter] using weight_le_clashes S v
  have all : (∑ v : K → K, Fintype.card K * weight S v) ≤ (across S).card * Fintype.card (K→K) := calc
    _ ≤ ∑ v : K → K, Fintype.card K * (∑ e ∈ across S, clash v e) :=
      sum_le_sum (fun v _ => Nat.mul_le_mul_left _ (point v))
    _ = ∑ e ∈ across S, Fintype.card K * (∑ v : K → K, clash v e) := by
      simp only [Finset.mul_sum]; rw [sum_comm]
    _ ≤ ∑ _e ∈ across S, Fintype.card (K→K) := sum_le_sum pair
    _ = _ := by simp
  by_contra! bad
  have gt : (∑ _v : K → K, (across S).card) < ∑ v : K→K, Fintype.card K * weight S v :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) (fun v _ => bad v)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at gt
  rw [Nat.mul_comm (across S).card] at all
  exact (Nat.not_lt_of_ge all) (by simpa using gt)

/-- Greedy translation when the previously placed, larger shapes forbid fewer than all offsets. -/
theorem ordered_pack {I : Type*} [DecidableEq I] (R : I → Finset K) (s₀ : Finset I)
    (budget : ∀ s ⊆ s₀, ∀ i ∈ s, (∀ j ∈ s, (R i).card ≤ (R j).card) →
      (∑ j ∈ s.erase i, (R i).card*(R j).card) < Fintype.card K) :
    ∃ h : I → K, ∀ i ∈ s₀, ∀ j ∈ s₀, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j := by
  classical
  suffices hs : ∀ s ⊆ s₀, ∃ h : I → K, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j by
    exact hs s₀ (by rfl)
  intro s incl
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases nonempty : s.Nonempty
    · obtain ⟨i,hi,small⟩ := s.exists_min_image (fun j => (R j).card) nonempty
      let t := s.erase i
      obtain ⟨h, placed⟩ := ih t (Finset.erase_ssubset hi) ((erase_subset i s).trans incl)
      let differences (j : I) := ((R j) ×ˢ (R i)).image (fun p => p.1+h j-p.2)
      let bad := t.biUnion differences
      have count : bad.card ≤ ∑ j ∈ t, (R i).card*(R j).card := calc
        _ ≤ ∑ j ∈ t, (differences j).card := Finset.card_biUnion_le
        _ ≤ _ := sum_le_sum fun j _ => by
          simpa only [Finset.card_product, Nat.mul_comm (R j).card] using
            (Finset.card_image_le (s:=(R j) ×ˢ (R i)) (f:=fun p => p.1+h j-p.2))
      have enough : bad.card < Fintype.card K := count.trans_lt (budget s incl i hi small)
      obtain ⟨x,hx⟩ : ∃ x : K, x ∉ bad := by
        by_contra! all
        have inc : (Finset.univ : Finset K) ⊆ bad := fun x _ => all x
        have := Finset.card_le_card inc
        simp only [card_univ] at this
        omega
      have apart (j : I) (hj : j ∈ t) (a : K) (ha : a ∈ R i) (b : K) (hb : b ∈ R j) :
          a+x ≠ b+h j := by
        intro eq
        have mem : b+h j-a ∈ differences j :=
          mem_image_of_mem _ (mem_product.mpr ⟨hb,ha⟩ : (b,a) ∈ (R j) ×ˢ (R i))
        have e : x = b+h j-a := (eq_sub_iff_add_eq).2 ((add_comm x a).trans eq)
        exact hx (e ▸ mem_biUnion.mpr ⟨j,hj,mem⟩)
      refine ⟨Function.update h i x, ?_⟩
      intro j hj k hk ne a ha b hb
      by_cases ji : j=i
      · subst j
        simpa [Function.update_of_ne ne.symm] using apart k (mem_erase.mpr ⟨ne.symm,hk⟩) a ha b hb
      · by_cases ki : k=i
        · subst k
          simpa [Function.update_of_ne ji] using (apart j (mem_erase.mpr ⟨ji,hj⟩) b hb a ha).symm
        · simpa [Function.update_of_ne ji,Function.update_of_ne ki] using
            placed j (mem_erase.mpr ⟨ji,hj⟩) k (mem_erase.mpr ⟨ki,hk⟩) ne a ha b hb
    · refine ⟨fun _ => 0, fun i hi => ?_⟩
      exact (nonempty ⟨i,hi⟩).elim

/-- Disjoint translates for a family with small sum of ordered within-row pairs. -/
theorem sparse_pack {I : Type*} [DecidableEq I] (R : I → Finset K) (s : Finset I)
    (size : ∑ i ∈ s, (R i).card ≤ Fintype.card K)
    (light : 2 * (∑ i ∈ s, (R i).card*((R i).card-1)) < Fintype.card K) :
    ∃ h : I → K, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j := by
  classical
  apply ordered_pack R s
  intro u incl i hi small
  let t := u.erase i
  have size' : (∑ j ∈ u, (R j).card) ≤ Fintype.card K :=
    (Finset.sum_le_sum_of_subset_of_nonneg incl (by intros; omega)).trans size
  have light' : 2*(∑ j ∈ u, (R j).card*((R j).card-1)) < Fintype.card K :=
    (Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset_of_nonneg incl (by intros; omega))).trans_lt light
  have sz := u.sum_erase_add (fun j => (R j).card) hi
  have wt := u.sum_erase_add (fun j => (R j).card*((R j).card-1)) hi
  change (∑ j ∈ t, (R j).card) + _ = _ at sz
  change (∑ j ∈ t, (R j).card*((R j).card-1)) + _ = _ at wt
  change (∑ j ∈ t, (R i).card*(R j).card) < Fintype.card K
  by_cases smallrow : (R i).card ≤ 1
  · by_cases zero : (R i).card = 0
    · simp only [zero, zero_mul, Finset.sum_const_zero]
      omega
    · have one : (R i).card = 1 := by omega
      simp only [one, one_mul]
      omega
  · have individual (j) (hj : j ∈ t) :
        (R i).card*(R j).card ≤ 2*((R j).card*((R j).card-1)) := by
      have m := small j (Finset.mem_of_mem_erase hj)
      have v : (R i).card ≤ 2*((R j).card-1) := by omega
      simpa only [Nat.mul_assoc, Nat.mul_comm ((R j).card-1) (R j).card] using
        Nat.mul_le_mul_right (R j).card v
    have total : (∑ j ∈ t, (R i).card*(R j).card) ≤ 2*(∑ j ∈ t, (R j).card*((R j).card-1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum individual
    omega

/-- One vertical and one horizontal move put a sparse set in distinct columns. -/
theorem transversal_of_across (S : Finset (K × K)) (size : S.card ≤ Fintype.card K)
    (density : 2*(across S).card < Fintype.card K * Fintype.card K) :
    ∃ v h : K → K, Function.Injective (fun P : S => P.val.1 + h (height v P.val)) := by
  classical
  obtain ⟨v,hv⟩ := light_vertical S
  have bound : 2*weight S v < Fintype.card K := by
    by_contra! nh
    have lower := Nat.mul_le_mul_left (Fintype.card K) nh
    have upper := Nat.mul_le_mul_left 2 hv
    rw [← Nat.mul_assoc, Nat.mul_comm (Fintype.card K) 2, Nat.mul_assoc] at lower
    omega
  let R := fun y => (fiber S v y).image Prod.fst
  have unique {P Q : K×K} (hx : P.1=Q.1) (hy : height v P=height v Q) : P=Q := by
    apply Prod.ext hx
    unfold height at hy
    rw [hx] at hy
    exact add_right_cancel hy
  have card (y : K) : (R y).card=(fiber S v y).card := by
    apply card_image_of_injOn
    intro P hp Q hq eq
    exact unique eq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have total : ∑ y : K, (R y).card = S.card := by
    simp_rw [card]
    simpa [fiber] using sum_card_fiberwise_eq_card_filter S (univ : Finset K) (height v)
  obtain ⟨h,hh⟩ := sparse_pack R univ (total.trans_le size) (by simpa only [card,weight] using bound)
  refine ⟨v,h,?_⟩
  intro P Q eq
  change P.val.1 + h (height v P.val) = Q.val.1 + h (height v Q.val) at eq
  by_cases same : height v P.val = height v Q.val
  · rw [same] at eq
    exact Subtype.ext (unique (add_right_cancel eq) same)
  · have mem (X : S) : X.val.1 ∈ R (height v X.val) :=
      mem_image_of_mem Prod.fst (mem_filter.mpr ⟨X.property,rfl⟩)
    exact (hh _ (mem_univ _) _ (mem_univ _) same _ (mem P) _ (mem Q) eq).elim

theorem partial_transversal (S : Finset (K × K)) (size : S.card ≤ Fintype.card K)
    (density : 2*(S.card*(S.card-1)) < Fintype.card K * Fintype.card K) :
    ∃ v h : K → K, Function.Injective (fun P : S => P.val.1 + h (height v P.val)) := by
  apply transversal_of_across S size
  have sub : (across S).card ≤ S.offDiag.card := card_le_card (filter_subset _ _)
  have exactCount : S.offDiag.card = S.card*(S.card-1) := by rw [offDiag_card, Nat.mul_sub, Nat.mul_one]
  rw [exactCount] at sub
  exact (Nat.mul_le_mul_left 2 sub).trans_lt density

/-- The row-first Fin n coordinates of mo-271115, including every composite side. -/
theorem board {n : Nat} [NeZero n] (S : Finset (Fin n × Fin n)) (size : S.card ≤ n)
    (density : 2*(S.card*(S.card-1)) < n*n) :
    ∃ v h : Fin n → Fin n,
      Function.Injective (fun P : S => P.val.2 + h (P.val.1 + v P.val.2)) := by
  classical
  let T := S.image Prod.swap
  have card : T.card = S.card := Finset.card_image_of_injective _ Prod.swap_injective
  obtain ⟨v,h,hh⟩ := partial_transversal T (by simpa only [card,Fintype.card_fin] using size)
    (by simpa only [card,Fintype.card_fin] using density)
  refine ⟨v,h,?_⟩
  intro P Q eq
  let swapCell (X : S) : T := ⟨X.val.swap, mem_image_of_mem _ X.property⟩
  have e : swapCell P = swapCell Q := hh (a₁:=swapCell P) (a₂:=swapCell Q) eq
  exact Subtype.ext (Prod.swap_injective (congrArg Subtype.val e))

/-- In particular, a single shuffle suffices for any ceil(2n/3) marks. -/
theorem two_thirds {n : Nat} [NeZero n] (hn : 3 ≤ n) (S : Finset (Fin n × Fin n))
    (hm : S.card ≤ (2*n+2)/3) :
    ∃ v h : Fin n → Fin n,
      Function.Injective (fun P : S => P.val.2 + h (P.val.1 + v P.val.2)) := by
  apply board S (by omega)
  have h1 : 3*S.card ≤ 2*n+2 := by omega
  have h2 : 3*(S.card-1) ≤ 2*n-1 := by omega
  have pair := Nat.mul_le_mul h1 h2
  have high : 2*((2*n+2)*(2*n-1)) < 9*(n*n) := by
    zify [show 1 ≤ 2*n by omega]
    nlinarith [sq_pos_of_pos (show (0:Int) < n-2 by omega)]
  nlinarith only [pair, high]

private def allowance (k : Nat) : Nat :=
  [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,3,3,4,4,4,5,5,6,6,7,7,8,8,9][k]?.getD 0

private theorem cert : ∀ b t : Fin 33, b.val+t.val ≤ 32 →
    b.val*t.val + (35-b.val)*allowance t.val < 35*(allowance (b.val+t.val)+1) := by decide +kernel
private theorem nine : ∀ k : Fin 33, allowance k.val ≤ 9 := by decide +kernel

private theorem overlap (A B : Finset K) :
    ∃ x : K, Fintype.card K * (A ∩ B.image (fun b => b+x)).card ≤ A.card*B.card := by
  classical
  let pairs := fun x => (A ×ˢ B).filter (fun p => p.1-p.2=x)
  have sum : (∑ x : K, (pairs x).card) = A.card*B.card := by
    simpa [pairs] using sum_card_fiberwise_eq_card_filter (A ×ˢ B) (univ : Finset K)
      (fun p => p.1-p.2)
  obtain ⟨x,hx⟩ : ∃ x, Fintype.card K * (pairs x).card ≤ A.card*B.card := by
    by_contra! no
    have gt := sum_lt_sum_of_nonempty (univ_nonempty (α:=K)) (fun x _ => no x)
    rw [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,sum] at gt
    simp at gt
  refine ⟨x, (Nat.mul_le_mul_left _ ?_).trans hx⟩
  apply card_le_card_of_injOn (fun y => (y,y-x))
  · intro y hy
    obtain ⟨ha, hb⟩ := mem_inter.mp hy
    obtain ⟨b,hb,eq⟩ := mem_image.mp hb
    subst y
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,by simpa using hb⟩,by simp⟩
  · exact fun _ _ _ _ eq => congrArg Prod.fst eq

private def covered {I : Type*} (B : I → Finset K) (s : Finset I) (v : I → K) :=
  s.biUnion (fun i => (B i).image (fun y => y+v i))

private theorem vertical32 {I : Type*} [DecidableEq I] (B : I → Finset K) (s : Finset I)
    (hn : 35 ≤ Fintype.card K) (small : (∑ j ∈ s, (B j).card) ≤ 32) :
    ∃ v : I → K, (∑ j ∈ s, (B j).card) ≤ (covered B s v).card + allowance (∑ j ∈ s, (B j).card) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert i s fresh ih =>
    simp only [sum_insert fresh] at small ⊢
    let b := (B i).card
    let t := ∑ j ∈ s, (B j).card
    change b+t ≤ 32 at small
    obtain ⟨v,old⟩ := ih (by omega)
    let A := covered B s v
    change t ≤ A.card + allowance t at old
    have limit : A.card ≤ t := calc
      _ ≤ ∑ j ∈ s, ((B j).image (fun y => y+v j)).card := card_biUnion_le
      _ ≤ _ := sum_le_sum fun _ _ => card_image_le
    obtain ⟨x,hx⟩ := overlap A (B i)
    let X := (B i).image (fun y => y+x)
    let l := (A ∩ X).card
    have cardX : X.card = b := card_image_of_injective _ (fun _ _ h => add_right_cancel h)
    have combine := card_union_add_card_inter A X
    change (A ∪ X).card + l = A.card + X.card at combine
    rw [cardX] at combine
    let w := Function.update v i x
    have cover : covered B (insert i s) w = A ∪ X := by
      unfold covered
      rw [Finset.biUnion_insert]
      have oldsets : s.biUnion (fun j => (B j).image (fun y => y+w j)) = A := by
        apply Finset.biUnion_congr rfl
        intro j hj
        have ne : j ≠ i := fun eq => fresh (eq ▸ hj)
        simp [w,Function.update_of_ne ne]
      rw [oldsets]
      simp [w,X,union_comm]
    refine ⟨w,?_⟩
    change b+t ≤ (covered B (insert i s) w).card + allowance (b+t)
    rw [cover]
    have L : 35*l ≤ A.card*b := (Nat.mul_le_mul_right l hn).trans hx
    have c := cert ⟨b,by omega⟩ ⟨t,by omega⟩ small
    change b*t + (35-b)*allowance t < 35*(allowance (b+t)+1) at c
    have e : t - A.card ≤ allowance t := by omega
    have product := Nat.mul_le_mul_left (35-b) e
    have hb : b≤35 := by omega
    zify [hb,limit] at product c L combine ⊢
    nlinarith

private theorem horizontal_cert : ∀ k t e : Fin 11, 2 ≤ k.val → t.val*(k.val-1) ≤ e.val →
    e.val+(k.val-1) ≤ 9 → k.val*(e.val+t.val) ≤ 32 := by decide +kernel

private theorem horizontal32 {I : Type*} [Fintype I] [DecidableEq I] (R : I → Finset K)
    (hn : 35 ≤ Fintype.card K) (size : (∑ i, (R i).card) ≤ 32)
    (excess : (∑ i, ((R i).card-1)) ≤ 9) :
    ∃ h : I → K, ∀ i ∈ univ, ∀ j ∈ univ, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j := by
  classical
  apply ordered_pack R univ
  intro s _ i hi minimum
  let t := s.erase i
  let k := (R i).card
  let e := ∑ j ∈ t, ((R j).card-1)
  have subsize : (∑ j ∈ t, (R j).card) ≤ 32 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ t) (by intros; omega)).trans size
  have subex : (∑ j ∈ s, ((R j).card-1)) ≤ 9 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (by intros; omega)).trans excess
  have exactSum := s.sum_erase_add (fun j => (R j).card-1) hi
  change e+(k-1) = _ at exactSum
  change (∑ j ∈ t, k*(R j).card) < Fintype.card K
  rw [← Finset.mul_sum]
  by_cases low : k ≤ 1
  · have := Nat.mul_le_mul_right (∑ j ∈ t, (R j).card) low
    omega
  · have card (j) (hj : j ∈ t) : k ≤ (R j).card := minimum j (mem_of_mem_erase hj)
    have total : (∑ j ∈ t, (R j).card) = e+t.card := calc
      _ = ∑ j ∈ t, (((R j).card-1)+1) :=
        sum_congr rfl fun j hj => by have := card j hj; omega
      _ = _ := by simp [e,Finset.sum_add_distrib]
    have lower : t.card*(k-1) ≤ e := calc
      _ = ∑ _j ∈ t, (k-1) := by simp
      _ ≤ _ := sum_le_sum fun j hj => Nat.sub_le_sub_right (card j hj) 1
    have tc : t.card ≤ e := by
      have one := Nat.mul_le_mul_left t.card (show 1 ≤ k-1 by omega)
      omega
    have hk : 2 ≤ k := by omega
    have h9 : e+(k-1) ≤ 9 := by omega
    have b := horizontal_cert ⟨k,by omega⟩ ⟨t.card,by omega⟩ ⟨e,by omega⟩ hk lower h9
    change k*(e+t.card) ≤ 32 at b
    rw [total]
    omega

/-- The 32-mark one-shuffle packing lemma, in (column,row) coordinates. -/
theorem group32 (S : Finset (K×K)) (hn : 35 ≤ Fintype.card K) (hs : S.card ≤ 32) :
    ∃ v h : K → K, Function.Injective (fun P : S => P.val.1 + h (height v P.val)) := by
  classical
  let col := fun c => S.filter (fun P => P.1=c)
  let B := fun c => (col c).image Prod.snd
  have bc (c : K) : (B c).card = (col c).card := by
    apply card_image_of_injOn
    intro P hp Q hq eq
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
  have columnTotal : (∑ c, (B c).card) = S.card := by
    simp_rw [bc]
    simpa [col] using sum_card_fiberwise_eq_card_filter S (univ : Finset K) Prod.fst
  obtain ⟨v,spread⟩ := vertical32 B univ hn (columnTotal.trans_le hs)
  rw [columnTotal] at spread
  let R := fun y => (fiber S v y).image Prod.fst
  have unique {P Q : K×K} (hx : P.1=Q.1) (hy : height v P=height v Q) : P=Q := by
    apply Prod.ext hx
    unfold height at hy
    rw [hx] at hy
    exact add_right_cancel hy
  have rc (y : K) : (R y).card = (fiber S v y).card := by
    apply card_image_of_injOn
    intro P hp Q hq eq
    exact unique eq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have rowTotal : (∑ y, (R y).card) = S.card := by
    simp_rw [rc]
    simpa [fiber] using sum_card_fiberwise_eq_card_filter S (univ : Finset K) (height v)
  have cover : covered B univ v = univ.filter (fun y => 0 < (R y).card) := by
    ext y
    simp only [covered,mem_biUnion,mem_univ,true_and,mem_image,mem_filter,rc,card_pos]
    constructor
    · rintro ⟨c,r,hr,rfl⟩
      obtain ⟨P,hp,rfl⟩ := mem_image.mp hr
      obtain ⟨hp,ex⟩ := mem_filter.mp hp
      exact ⟨P,mem_filter.mpr ⟨hp,by simp [height,ex]⟩⟩
    · rintro ⟨P,hp⟩
      obtain ⟨hp,hy⟩ := mem_filter.mp hp
      exact ⟨P.1,P.2,mem_image_of_mem Prod.snd (mem_filter.mpr ⟨hp,rfl⟩),hy⟩
  rw [cover,card_filter] at spread
  have eq : (∑ y, ((R y).card-1)) + (∑ y, if 0 < (R y).card then 1 else 0) = S.card := by
    rw [← rowTotal, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    split <;> omega
  have bounded := nine ⟨S.card,by omega⟩
  change allowance S.card ≤ 9 at bounded
  obtain ⟨h,sep⟩ := horizontal32 R hn (rowTotal.trans_le hs) (by omega)
  refine ⟨v,h,?_⟩
  intro P Q eq'
  change P.val.1+h (height v P.val) = Q.val.1+h (height v Q.val) at eq'
  by_cases same : height v P.val = height v Q.val
  · rw [same] at eq'
    exact Subtype.ext (unique (add_right_cancel eq') same)
  · have mem (X : S) : X.val.1 ∈ R (height v X.val) :=
      mem_image_of_mem Prod.fst (mem_filter.mpr ⟨X.property,rfl⟩)
    exact (sep _ (mem_univ _) _ (mem_univ _) same _ (mem P) _ (mem Q) eq').elim

/-- Exactly the support used by the all-size diameter argument. -/
theorem repair_board {n : Nat} [NeZero n] (hn : 35 ≤ n) (S : Finset (Fin n × Fin n))
    (hm : S.card ≤ if n < 48 then 32 else (2*n+2)/3) :
    ∃ v h : Fin n → Fin n,
      Function.Injective (fun P : S => P.val.2 + h (P.val.1 + v P.val.2)) := by
  classical
  split at hm
  · let T := S.image Prod.swap
    have card : T.card = S.card := Finset.card_image_of_injective _ Prod.swap_injective
    obtain ⟨v,h,hh⟩ := group32 T (by simpa using hn) (card.trans_le hm)
    refine ⟨v,h,?_⟩
    intro P Q eq
    let sw (X : S) : T := ⟨X.val.swap, mem_image_of_mem _ X.property⟩
    exact Subtype.ext (Prod.swap_injective (congrArg Subtype.val (hh (a₁:=sw P) (a₂:=sw Q) eq)))
  · exact two_thirds (by omega) S hm

end ToroidalPartial

namespace ToroidalShuffle
open OMA.S_mo_271115 Equiv Finset
variable {n : ℕ} [NeZero n]

/-- The finite permutation theorem used by the local repair. -/
def twoCycles (n : ℕ) [NeZero n] : Prop :=
  ∀ f : Perm (Fin n), Perm.sign f = 1 → ∃ e d : Perm (Fin n),
    f = rotation d * rotation e

omit [NeZero n] in
private theorem flip_run (ms : List (Move n)) (p : Cell n) :
    (ms.map Sum.swap).foldl advance p = (ms.foldl advance p.swap).swap := by
  induction ms generalizing p with
  | nil => simp
  | cons m ms ih => cases m <;> simp [ih,advance,shiftRows,shiftColumns]

private theorem pair_moves (c : Shifts n) (d e : Perm (Fin n)) :
    ∃ ms : List (Move n), ms.length=9 ∧ ∀ p : Cell n, ms.foldl advance p =
      if p.1=c p.2 then (c ((rotation d * rotation e) p.2), (rotation d * rotation e) p.2) else p := by
  let h (f : Perm (Fin n)) : Shifts n := fun r => f r-c r
  let v (f : Perm (Fin n)) : Shifts n := fun j => -f.symm j
  let tick : Shifts n := fun r => if r=0 then 1 else 0
  let row : List (Move n) := [.inl (h e),.inr (v e),.inl tick,.inr (-v e),
    .inl (-h e+h d),.inr (v d),.inl tick,.inr (-v d),.inl (-h d)]
  have merge (q : Cell n) (a b : Shifts n) :
      advance q (.inl (a+b)) = advance (advance q (.inl a)) (.inl b) := by
    cases q; simp [advance,shiftRows,add_assoc]
  have act (p : Cell n) : row.foldl advance p =
      (cycleMoves c d).foldl advance ((cycleMoves c e).foldl advance p) := by
    simp only [row,cycleMoves,h,v,tick,List.foldl_cons,List.foldl_nil,merge]
  refine ⟨row.map Sum.swap,rfl,?_⟩
  rintro ⟨r,j⟩
  rw [flip_run,act,cycleMoves_apply,cycleMoves_apply]
  by_cases hj : r=c j
  · simp [hj,rotation,finRotate_apply]
  · simp [hj]

private theorem chart (S : Finset (Cell n)) (hn : 35 ≤ n)
    (bound : S.card ≤ if n<48 then 32 else (2*n+2)/3) :
    ∃ (v h c : Shifts n), let g := (colPerm v).trans (rowPerm h)
      ∀ p ∈ S, (g p).1=c (g p).2 := by
  classical
  obtain ⟨v,h,inj⟩ := ToroidalPartial.repair_board hn S bound
  let g := (colPerm v).trans (rowPerm h)
  let c (j : Fin n) := if h : ∃ x : S, (g x).2=j then (g h.choose).1 else 0
  refine ⟨v,h,c,?_⟩
  dsimp only
  intro p hp
  let x : S := ⟨p,hp⟩
  have mem : ∃ z : S, (g z).2=(g p).2 := ⟨x,rfl⟩
  have eq : mem.choose = x := inj mem.choose_spec
  change (g p).1=c (g p).2
  simp only [c,dif_pos mem]
  rw [eq]

private theorem realized (v h c : Shifts n) (f : Perm (Fin n)) (hf : Perm.sign f=1)
    (cycles : twoCycles n) :
    let g := (colPerm v).trans (rowPerm h)
    ∃ mid : List (Move n), mid.length ≤ 11 ∧ ∀ p : Cell n,
      (Sum.inr v :: (mid ++ [Sum.inr (-v)])).foldl advance p =
        if (g p).1=c (g p).2 then g.symm (c (f (g p).2),f (g p).2) else p := by
  obtain ⟨e,d,he⟩ := cycles f hf
  obtain ⟨ms,lm,hm⟩ := pair_moves c d e
  refine ⟨[Sum.inl h] ++ ms ++ [Sum.inl (-h)],by simp [lm],?_⟩
  intro p
  let g := (colPerm v).trans (rowPerm h)
  simp only [List.foldl_cons,List.foldl_append,List.foldl_nil]
  change g.symm (ms.foldl advance (g p)) = if (g p).1=c (g p).2 then g.symm (c (f (g p).2),f (g p).2) else p
  rw [hm,← he]
  split <;> simp

omit [NeZero n] in
private theorem even_action (g : Perm (Cell n)) (c : Shifts n)
    (s : Perm (Cell n)) (a b : Cell n → Fin n) (moves : ∀ p, b (s p)=a p)
    (xs ys : Cell n) (hne : xs≠ys) (color : a xs=a ys)
    (chart : ∀ p, p∈s.support ∨ p=xs ∨ p=ys → (g p).1=c (g p).2) :
    ∃ f : Perm (Fin n), Perm.sign f=1 ∧ ∀ p : Cell n,
      b (if (g p).1=c (g p).2 then g.symm (c (f (g p).2),f (g p).2) else p)=a p := by
  classical
  let idx (p : Cell n) := (g p).2
  let pt (j : Fin n) := g.symm (c j,j)
  have ip (j) : idx (pt j)=j := by simp [idx,pt]
  have pi (p) (h : (g p).1=c (g p).2) : pt (idx p)=p := by
    apply g.injective
    simp only [pt,idx,apply_symm_apply]
    exact Prod.ext h.symm rfl
  let next (j : Fin n) := idx (s (pt j))
  have action (j) : pt (next j)=s (pt j) := by
    by_cases h : pt j ∈ s.support
    · exact pi _ (chart _ (Or.inl (s.apply_mem_support.mpr h)))
    · simp [next,Perm.notMem_support.mp h,ip]
  have inj : Function.Injective next := by
    intro x y h
    have hh := s.injective ((action x).symm.trans ((congrArg pt h).trans (action y)))
    simpa only [ip] using congrArg idx hh
  let d := Equiv.ofBijective next ⟨inj,Finite.surjective_of_injective inj⟩
  have send (j) : b (pt (d j))=a (pt j) := by
    change b (pt (next j))=_
    rw [action,moves]
  have px := pi xs (chart _ (Or.inr (Or.inl rfl)))
  have py := pi ys (chart _ (Or.inr (Or.inr rfl)))
  have ij : idx xs ≠ idx ys := fun h => hne (px.symm.trans ((congrArg pt h).trans py))
  obtain ⟨f,sign,sends⟩ : ∃ f : Perm (Fin n), Perm.sign f=1 ∧ ∀ j, b (pt (f j))=a (pt j) := by
    rcases Int.units_eq_one_or (Perm.sign d) with pos|neg
    · exact ⟨d,pos,send⟩
    · refine ⟨d * Equiv.swap (idx xs) (idx ys),by simp [Perm.sign_swap ij,neg],?_⟩
      intro j
      rw [Perm.mul_apply,send]
      by_cases hx : j=idx xs
      · subst j; simp [px,py,color]
      by_cases hy : j=idx ys
      · subst j; simp [px,py,color]
      · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  refine ⟨f,sign,?_⟩
  intro p
  split
  · rename_i on
    exact (sends (idx p)).trans (congrArg a (pi p on))
  · rename_i off
    have fixed := Perm.notMem_support.mp (fun h => off (chart p (Or.inl h)))
    simpa only [fixed] using moves p

theorem local_of_two_cycles (hn : 35 ≤ n) (cycles : twoCycles n) : localSteps n := by
  classical
  intro a b ha s small sends
  by_cases trivial : s.support=∅
  · have sid := Perm.support_eq_empty_iff.mp trivial
    refine ⟨0,0,[],by simp,?_⟩
    intro p
    simpa [sid,advance,shiftColumns] using sends p
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr trivial
  have strict : s.support.card<n := by
    unfold ToroidalDiameter.width at small
    split at small <;> omega
  let fiber := univ.filter (fun p => a p=a x)
  have lc : fiber.card=n := ha (a x)
  obtain ⟨y,hy,fresh⟩ : ∃ y ∈ fiber, y ∉ s.support :=
    exists_mem_notMem_of_card_lt_card (strict.trans_eq lc.symm)
  let S := insert y s.support
  have bound : S.card ≤ if n<48 then 32 else (2*n+2)/3 := by
    dsimp [S]; rw [card_insert_of_notMem fresh]
    unfold ToroidalDiameter.width at small
    split <;> rename_i side <;> simp [side] at small <;> omega
  obtain ⟨v,h,c,located⟩ := chart S hn bound
  let g := (colPerm v).trans (rowPerm h)
  have cover (p) (hp : p∈s.support ∨ p=x ∨ p=y) : (g p).1=c (g p).2 := by
    apply located
    rcases hp with h|rfl|rfl
    · exact mem_insert_of_mem h
    · exact mem_insert_of_mem hx
    · exact mem_insert_self _ _
  obtain ⟨f,sign,works⟩ := even_action g c s a b sends x y (fun eq => fresh (eq ▸ hx))
    (mem_filter.mp hy).2.symm cover
  obtain ⟨ms,lm,hm⟩ := realized v h c f sign cycles
  exact ⟨v,-v,ms,lm,fun p => (congrArg b (hm p)).trans (works p)⟩

/-- Only the symmetric-group factorization is left in this implication. -/
theorem diameter_of_two_cycles (hn : 35 ≤ n) (cycles : twoCycles n) :
    diameterAtMost n (6*n-3) := diameter_of_local hn (local_of_two_cycles hn cycles)

end ToroidalShuffle

/-! The factorization of an even permutation into two full cycles, followed by
the unconditional move bound for balanced toroidal boards. In the induction,
remove a fixed vertex, or remove two moved vertices before putting one into
each factor. Exchanging the two added vertices joins the factors into full cycles. -/
namespace ToroidalCycles
open Equiv ToroidalAverage

private abbrev up {n} (f : P n) := place 0 f
private abbrev add {n} (y : Fin n) (f : P n) := place y.succ f

private theorem add_eq {n} (y : Fin n) (f : P n) : add y f = swap 0 y.succ * up f := by
  apply Equiv.ext; intro i
  induction i using Fin.cases with
  | zero => simp [add,up,place]
  | succ i => simp [add,up,place]

private theorem up_mul {n} (a b : P n) : up (a*b)=up a*up b := by
  apply Equiv.ext; intro i
  induction i using Fin.cases <;> simp [up,place]

private theorem up_swap {n} (a b : Fin n) : up (swap a b)=swap a.succ b.succ := by
  apply Equiv.ext; intro i
  induction i using Fin.cases with
  | zero => simp [up,place,swap_apply_of_ne_of_ne,Ne.symm (Fin.succ_ne_zero _)]
  | succ i =>
    simp only [up,place,Perm.decomposeFin_symm_apply_succ,swap_self,refl_apply]
    exact (Fin.succ_injective n).map_swap a b i

private theorem commute_swap {n} (f : P n) (x y : Fin n) :
    f*swap x y = swap (f x) (f y)*f := by
  apply Equiv.ext; intro z
  exact f.injective.map_swap x y z

private theorem double_up_comm {n} (A : P n) :
    up (up A) * swap 0 (0 : Fin (n+1)).succ = swap 0 (0 : Fin (n+1)).succ * up (up A) := by
  rw [commute_swap]
  simp [up,place]

private theorem cross {n} (j k : Fin n) (a b : P n) :
    add (j.succ) (add k (a*b)) =
      add 0 (add j a) * add 0 (add (a.symm k) b) := by
  let t : P (n+2) := swap 0 (0 : Fin (n+1)).succ
  let J : P (n+2) := swap (0 : Fin (n+1)).succ j.succ.succ
  let K : P (n+2) := swap (0 : Fin (n+1)).succ k.succ.succ
  let V : P (n+2) := swap (0 : Fin (n+1)).succ (a.symm k).succ.succ
  let A := up (up a)
  let B := up (up b)
  have tj : t * J = swap 0 j.succ.succ * t := by
    have hj : j.succ.succ ≠ (0 : Fin (n+1)).succ := Fin.succ_injective _ |>.ne (Fin.succ_ne_zero _)
    change t * swap _ _ = _
    rw [commute_swap]
    simp only [t,swap_apply_right,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hj]
  have av : A*V = K*A := by
    rw [commute_swap]; simp [A,up,place,K]
  have tt : t*t=1 := by simp [t]
  have at' : A*t=t*A := double_up_comm a
  simp only [add_eq,up_mul,up_swap]
  change swap 0 j.succ.succ * (K*(A*B)) = (t*(J*A))*(t*(V*B))
  calc
    _ = swap 0 j.succ.succ * (A*(V*B)) := by simp only [← mul_assoc,av]
    _ = (t*J)*(t*A)*(V*B) := by
      have cancel : t*(t*A)=A := by rw [←mul_assoc,tt,one_mul]
      rw [tj,mul_assoc (swap _ _) t (t*A),cancel,mul_assoc]
    _ = _ := by rw [← at']; simp [mul_assoc]

private def fact {n} (f : P n) : Prop := ∃ a b : P n, full a ∧ full b ∧ f=a*b

private theorem add_fixed {n} [NeZero n] (a b : P n) (fa : full a) (fb : full b) :
    fact (up (a*b)) := by
  refine ⟨add (a 0) a,add 0 b,insert_full _ _ fa,insert_full _ _ fb,?_⟩
  have comm := commute_swap (up a) 0 (0 : Fin n).succ
  simp only [up,place,Perm.decomposeFin_symm_apply_zero,Perm.decomposeFin_symm_apply_succ,
    swap_self,refl_apply] at comm
  rw [up_mul,add_eq,add_eq,← comm,mul_assoc]
  congr 1
  simp [← mul_assoc]

private theorem pullback {n} (e f g : P n) (h : ∀ x, e (f x)=g (e x))
    (hg : fact g) : fact f := by
  obtain ⟨a,b,⟨ca,ha⟩,⟨cb,hb⟩,rfl⟩ := hg
  let back (u : P n) := (e.trans u).trans e.symm
  refine ⟨back a, back b, ⟨e.trans ca,?_⟩,⟨e.trans cb,?_⟩,?_⟩
  · intro x; simpa [back] using ha (e x)
  · intro x; simpa [back] using hb (e x)
  · apply Equiv.ext; intro x
    apply e.injective
    simpa [back] using h x

private theorem other_moved {n} (f : P n) (odd : Perm.sign f = -1) (j : Fin n) :
    ∃ y, y≠j ∧ f y≠y := by
  have moved : ∃ z, f z≠z := by
    by_contra! hall
    have id : f=1 := Equiv.ext hall
    simp [id] at odd
  obtain ⟨z,hz⟩ := moved
  by_cases hit : z=j
  · subst z; exact ⟨f j,hz,fun h => hz (f.injective h)⟩
  · exact ⟨z,hit,hz⟩

private theorem even_factor (n : ℕ) (f : P (n+1)) (hf : Perm.sign f=1) : fact f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have unique (x y : Fin (0+1)) : x=y := Fin.ext (by omega)
      exact ⟨1,1,⟨1,fun _ => unique _ _⟩,⟨1,fun _ => unique _ _⟩,Equiv.ext (fun _ => unique _ _)⟩
    | succ m =>
      obtain ⟨⟨p,d⟩,rfl⟩ := Perm.decomposeFin.symm.surjective f
      induction p using Fin.cases with
      | zero =>
        obtain ⟨a,b,fa,fb,h⟩ := ih m (by omega) d (by simpa using hf)
        rw [h]; exact add_fixed a b fa fb
      | succ j =>
        have odd : Perm.sign d = -1 := by
          rcases Int.units_eq_one_or (Perm.sign d) with pos|neg
          · simp [Fin.succ_ne_zero,pos] at hf
          · exact neg
        obtain ⟨y,hy,moved⟩ := other_moved d odd j
        cases m with
        | zero => exact (hy (Fin.ext (by omega))).elim
        | succ k =>
          let e := swap y 0
          let g := e.permCongr d
          have ed (x) : e (d x) = g (e x) := by simp [g]
          have ey : e y=0 := swap_apply_left _ _
          have jnz : e j≠0 := fun h => hy (e.injective (ey.trans h.symm))
          have gnz : g 0≠0 := by
            rw [←ey,←ed]
            exact e.injective.ne moved
          obtain ⟨J,hJ⟩ := Fin.exists_succ_eq_of_ne_zero jnz
          have route := relabel e d g ed j.succ
          apply pullback (up e) _ (add (e j) g) (by simpa [place,up,add] using route)
          obtain ⟨⟨z,u⟩,hu⟩ := Perm.decomposeFin.symm.surjective g
          have zg : z=g 0 := by rw [←hu]; simp
          obtain ⟨K,hK⟩ := Fin.exists_succ_eq_of_ne_zero (zg ▸ gnz : z≠0)
          have oddg : Perm.sign g = -1 := by simpa only [g,Perm.sign_permCongr] using odd
          rw [←hu,←hK] at oddg
          have even : Perm.sign u=1 := by simpa [Fin.succ_ne_zero] using oddg
          obtain ⟨a,b,fa,fb,hab⟩ := ih k (by omega) u even
          rw [←hJ,←hu,←hK,hab]
          exact ⟨_,_,insert_full _ _ (insert_full J a fa),
            insert_full _ _ (insert_full (a.symm K) b fb),cross J K a b⟩

theorem full_factorization {n : ℕ} [NeZero n] : ToroidalShuffle.twoCycles n := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    intro f hf
    obtain ⟨a,b,⟨e,he⟩,⟨d,hd⟩,rfl⟩ := even_factor n f hf
    have rotate (a e : P (n+1)) (h : ∀ x, e (a x)=finRotate (n+1) (e x)) :
        a=ToroidalShuffle.rotation e := by
      apply Equiv.ext; intro x
      apply e.injective
      simpa [ToroidalShuffle.rotation] using h x
    exact ⟨d,e,by rw [← rotate _ _ he,← rotate _ _ hd]⟩

end ToroidalCycles

namespace OMA.S_mo_271115

/-- The stronger bound holds for both parities at every side length at least 35. -/
theorem diameter_large (n : ℕ) (hn : 35 ≤ n) : diameterAtMost n (6*n-3) := by
  have : NeZero n := ⟨by omega⟩
  exact ToroidalShuffle.diameter_of_two_cycles hn ToroidalCycles.full_factorization

/-- Exactly the diameter conjunct of the proposed problem statement. -/
theorem diameter_requested (n : ℕ) (hn : 34 < n) :
    diameterAtMost n (if n%2=0 then 6*n-3 else 6*n+3) := by
  intro a b ha hb
  obtain ⟨ms,h,works⟩ := diameter_large n hn a b ha hb
  exact ⟨ms,by split <;> omega,works⟩

end OMA.S_mo_271115

theorem mo271115_sol_h3 : OMA.R_mo_271115_R2.H3 := by
  exact fun n hn _ => OMA.S_mo_271115.diameter_requested n hn

end OMAWrap_H3

theorem OMA.solution : type_of% @OMA.S_mo_271115.main :=
  OMA.R_mo_271115_R2.main mo271115_sol_h1 mo271115_sol_h2 mo271115_sol_h3
