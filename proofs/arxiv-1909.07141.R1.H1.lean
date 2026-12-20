import OMAReductions.R_arxiv_1909_07141_R1

-- Step arxiv-1909.07141.R1.H1: hypothesis H1 of reduction arxiv-1909.07141.R1
-- Credit: @poyih

-- Problem: arxiv-1909.07141
-- Credit: @apullin
-- The last-in, first-out rule is inspired by Takumi Abe, 2n−2 Cuts Are Optimal
-- for Cake-Cutting with Different Entitlements, https://doi.org/10.2139/ssrn.7825246.

namespace CakeLifo

variable {ι : Type} [DecidableEq ι]

-- A last-in, first-out run records one mark per agent and the service counts of those on the stack.
structure State (ι : Type) where
  stack : List (ι × ℕ)
  mark : ι → Option ℕ

def init (a : ι → ℕ) : State ι := ⟨[], fun i => some (a i)⟩

def Good (q : ι → ℕ) (s : State ι) : Prop :=
  (s.stack.map Prod.fst).Nodup ∧
    (∀ i, s.mark i = none ↔ i ∈ s.stack.map Prod.fst) ∧
    ∀ v ∈ s.stack, 0 < v.2 ∧ v.2 < q v.1

def push (s : State ι) (i : ι) (r : ℕ) : State ι :=
  ⟨(i,r) :: s.stack, Function.update s.mark i none⟩

def pop (s : State ι) (i : ι) (p : ℕ) : State ι :=
  ⟨s.stack.tail, Function.update s.mark i (some p)⟩

def replace (s : State ι) (i : ι) (r : ℕ) : State ι :=
  ⟨(i,r) :: s.stack.tail, s.mark⟩

def spin (q : ι → ℕ) (i : ι) (p : ℕ) (forward : Bool) (s : State ι) : State ι :=
  if s.mark i = some p ∧ 1 < q i then
    push s i (if forward then 1 else q i - 1)
  else
    match s.stack with
    | [] => s
    | (j,r) :: _ =>
      if i = j then
        if (if forward then r + 1 = q i else r = 1) then pop s i p
        else replace s i (if forward then r + 1 else r - 1)
      else s

abbrev step (q : ι → ℕ) (i : ι) (p : ℕ) := spin q i p true

def served (q : ι → ℕ) (i : ι) (p : ℕ) (s : State ι) : Prop :=
  (s.mark i = some p ∧ 0 < q i) ∨ s.stack.head?.map Prod.fst = some i

instance (q : ι → ℕ) (i : ι) (p : ℕ) (s : State ι) : Decidable (served q i p s) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem good_init (q a : ι → ℕ) : Good q (init a) := by simp [Good, init]

theorem good_push {q : ι → ℕ} {s : State ι} (h : Good q s)
    (i : ι) (p r : ℕ) (hm : s.mark i = some p) (hr : 0 < r ∧ r < q i) :
    Good q (push s i r) := by
  have hi : i ∉ s.stack.map Prod.fst := by
    intro e
    simpa [hm] using (h.2.1 i).2 e
  refine ⟨by rw [push, State.stack, List.map_cons, List.nodup_cons]; exact ⟨hi, h.1⟩, ?_, ?_⟩
  · intro j
    by_cases e : j = i
    · subst j
      simp [push]
    · simp [push, Function.update_of_ne e, e, h.2.1 j]
  · intro v hv
    simp only [push, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hr
    · exact h.2.2 _ hv

theorem good_pop {q : ι → ℕ} {s : State ι} (h : Good q s)
    (i : ι) (p r : ℕ) (l : List (ι × ℕ)) (hs : s.stack = (i,r) :: l) :
    Good q (pop s i p) := by
  have hn := h.1
  rw [hs, List.map_cons, List.nodup_cons] at hn
  refine ⟨by simpa [pop, hs] using hn.2, ?_, ?_⟩
  · intro j
    by_cases e : j = i
    · subst j
      simp [pop, hs, hn.1]
    · simpa [pop, hs, Function.update_of_ne e, e] using h.2.1 j
  · intro v hv
    exact h.2.2 v (by simp [hs, show v ∈ l by simpa [pop, hs] using hv])

theorem good_replace {q : ι → ℕ} {s : State ι} (h : Good q s)
    (i : ι) (r r' : ℕ) (l : List (ι × ℕ)) (hs : s.stack = (i,r) :: l)
    (hr : 0 < r' ∧ r' < q i) : Good q (replace s i r') := by
  have he : (replace s i r').stack.map Prod.fst = s.stack.map Prod.fst := by
    simp [replace, hs]
  refine ⟨he ▸ h.1, fun j => ?_, ?_⟩
  · rw [he]
    exact h.2.1 j
  · intro v hv
    simp only [replace, hs, List.tail_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hr
    · exact h.2.2 v (by simp [hs, hv])

theorem top_good {q : ι → ℕ} {s : State ι} (h : Good q s)
    {i : ι} {r : ℕ} {l : List (ι × ℕ)} (hs : s.stack = (i,r) :: l) :
    s.mark i = none ∧ 0 < r ∧ r < q i := by
  exact ⟨(h.2.1 i).2 (by simp [hs]), h.2.2 (i,r) (by simp [hs])⟩

theorem step_good {q : ι → ℕ} {s : State ι} (h : Good q s) (i : ι) (p : ℕ) :
    Good q (step q i p s) := by
  change Good q (spin q i p true s)
  unfold spin
  split
  · rename_i hc
    exact good_push h i p 1 hc.1 (by omega)
  · split
    · exact h
    · rename_i j r l hs
      by_cases hij : i = j
      · subst j
        simp only [if_true]
        have hr := top_good h hs
        split
        · exact good_pop h i p r l hs
        · exact good_replace h i r (r+1) l hs (by omega)
      · simpa [hij] using h

theorem spin_left {q : ι → ℕ} {s : State ι} (h : Good q s) (i : ι) (p : ℕ) :
    spin q i p false (step q i p s) = s := by
  by_cases ha : s.mark i = some p ∧ 1 < q i
  · have hup : Function.update (Function.update s.mark i none) i (some p) = s.mark := by
      rw [Function.update_idem, ← ha.1, Function.update_eq_self]
    simp [spin, ha, push, pop, hup]
  · cases hs : s.stack with
    | nil =>
      simp [spin, ha, hs]
    | cons v l =>
      obtain ⟨j, r⟩ := v
      by_cases hj : i = j
      · subst j
        have hr := top_good h hs
        have hq : 1 < q i := by omega
        by_cases hr' : r + 1 = q i
        · have hrq : q i - 1 = r := by omega
          have hup : Function.update (Function.update s.mark i (some p)) i none = s.mark := by
            rw [Function.update_idem, ← hr.1, Function.update_eq_self]
          simpa [spin, ha, hs, hr', pop, push, hq, hrq, hup, hr.1] using (show ({ stack := (i,r)::l, mark := s.mark } : State ι) = s from by cases s; simp_all)
        · have hne : r ≠ 0 := by omega
          simpa [spin, ha, hs, hr', replace, hr.1, hne] using (show ({ stack := (i,r)::l, mark := s.mark } : State ι) = s from by cases s; simp_all)
      · simp [spin, ha, hs, hj]

theorem step_inj {q : ι → ℕ} {s s' : State ι} (h : Good q s) (h' : Good q s')
    (i : ι) (p : ℕ) (e : step q i p s = step q i p s') : s = s' := by
  rw [← spin_left h i p, ← spin_left h' i p, e]

def scan (q : ι → ℕ) (w : ℕ → ι) (t d : ℕ) (s : State ι) : State ι :=
  (List.range' t d).foldl (fun u p => step q (w p) p u) s

@[simp] theorem scan_zero (q : ι → ℕ) (w : ℕ → ι) (t : ℕ) (s : State ι) :
    scan q w t 0 s = s := rfl

theorem scan_succ (q : ι → ℕ) (w : ℕ → ι) (t d : ℕ) (s : State ι) :
    scan q w t (d+1) s = step q (w (t+d)) (t+d) (scan q w t d s) := by
  simp [scan, List.range'_1_concat, List.foldl_append]

theorem scan_split (q : ι → ℕ) (w : ℕ → ι) (t a b : ℕ) (s : State ι) :
    scan q w t (a+b) s = scan q w (t+a) b (scan q w t a s) := by
  unfold scan
  rw [← List.foldl_append]
  congr 1
  simpa using (List.range'_append (s := t) (m := a) (n := b) (step := 1)).symm

theorem scan_good {q : ι → ℕ} {s : State ι} (h : Good q s) (w : ℕ → ι) (t d : ℕ) :
    Good q (scan q w t d s) := by
  induction d with
  | zero => exact h
  | succ d hd => rw [scan_succ]; exact step_good hd _ _

theorem scan_inj {q : ι → ℕ} {s s' : State ι} (h : Good q s) (h' : Good q s')
    (w : ℕ → ι) (t d : ℕ) (e : scan q w t d s = scan q w t d s') : s = s' := by
  induction d with
  | zero => exact e
  | succ d hd =>
    rw [scan_succ, scan_succ] at e
    exact hd (step_inj (scan_good h w t d) (scan_good h' w t d) _ _ e)


def top (s : State ι) (i : ι) : Prop := s.stack.head?.map Prod.fst = some i

inductive Move (q : ι → ℕ) (i : ι) (p : ℕ) (s : State ι) : State ι → Prop
  | enter (hm : s.mark i = some p) (hq : 1 < q i) : Move q i p s (push s i 1)
  | exit (r l) (hs : s.stack = (i,r) :: l) (hr : r+1 = q i) : Move q i p s (pop s i p)
  | collect (r l) (hs : s.stack = (i,r) :: l) (hr : r+1 ≠ q i) : Move q i p s (replace s i (r+1))
  | idle (ha : ¬ (s.mark i = some p ∧ 1 < q i)) (ht : ¬ top s i) : Move q i p s s

theorem move_step (q : ι → ℕ) (i : ι) (p : ℕ) (s : State ι) :
    Move q i p s (step q i p s) := by
  by_cases ha : s.mark i = some p ∧ 1 < q i
  · simpa [spin, ha] using Move.enter (q := q) (i := i) (p := p) (s := s) ha.1 ha.2
  · by_cases ht : top s i
    · cases hs : s.stack with
      | nil => simp [top, hs] at ht
      | cons v l =>
        rcases v with ⟨j,r⟩
        have hij : j = i := by simpa [top, hs] using ht
        subst j
        by_cases hr : r+1 = q i
        · simpa [spin, ha, hs, hr] using Move.exit (q := q) (i := i) (p := p) r l hs hr
        · simpa [spin, ha, hs, hr] using Move.collect (q := q) (i := i) (p := p) r l hs hr
    · have hs : step q i p s = s := by
        have ht' : ∀ r l, s.stack ≠ (i,r) :: l := by
          intro r l e
          exact ht (by simp [top, e])
        cases he : s.stack with
        | nil => simp [spin, ha, he]
        | cons v l =>
          rcases v with ⟨j,r⟩
          have hji : i ≠ j := by
            rintro rfl
            exact ht' _ _ he
          simp [spin, ha, he, hji]
      rw [hs]
      exact Move.idle ha ht

structure Clock (w : ℕ → ι) (a : ι → ℕ) (t : ℕ) (s : State ι) : Prop where
  waiting : ∀ i, t ≤ a i → s.mark i = some (a i)
  timed : ∀ i p, s.mark i = some p → p = a i ∨ (a i ≤ p ∧ p < t)
  colored : ∀ i p, s.mark i = some p → w p = i
  ordered : s.stack.Pairwise (fun x y => a y.1 < a x.1)

theorem clock_init (w : ℕ → ι) {a : ι → ℕ} (ha : ∀ i, w (a i) = i) :
    Clock w a 0 (init a) := by
  constructor
  · simp [init]
  · simp [init]
  · intro i p hp
    have : p = a i := by simpa [init, eq_comm] using hp
    subst p
    exact ha i
  · simp [init]

theorem Clock.activates {w : ℕ → ι} {a : ι → ℕ} {t : ℕ} {s : State ι}
    (c : Clock w a t s) {i : ι} (e : s.mark i = some t) : a i = t := by
  rcases c.timed i t e with h | h
  · exact h.symm
  · omega

theorem Clock.entered {w : ℕ → ι} {a q : ι → ℕ} {t : ℕ} {s : State ι}
    (c : Clock w a t s) (g : Good q s) (v : ι × ℕ) (hv : v ∈ s.stack) :
    a v.1 < t := by
  by_contra! h
  have e := (g.2.1 v.1).2 (List.mem_map_of_mem hv)
  rw [c.waiting _ h] at e
  cases e

theorem clock_step {q : ι → ℕ} {w : ℕ → ι} {a : ι → ℕ} {t : ℕ} {s : State ι}
    (c : Clock w a t s) (g : Good q s) :
    Clock w a (t+1) (step q (w t) t s) := by
  generalize hi : w t = i
  have hm := move_step q i t s
  generalize step q i t s = s' at hm ⊢
  cases hm with
  | enter hm hq =>
    have htime := c.activates hm
    constructor
    · intro j hj
      have hn : j ≠ i := by rintro rfl; omega
      simpa [push, Function.update_of_ne hn] using c.waiting j (by omega)
    · intro j p hp
      by_cases e : j = i
      · subst j; simp [push] at hp
      · have h := c.timed j p (by simpa [push, Function.update_of_ne e] using hp)
        omega
    · intro j p hp
      by_cases e : j = i
      · subst j; simp [push] at hp
      · exact c.colored j p (by simpa [push, Function.update_of_ne e] using hp)
    · change ((i,1) :: s.stack).Pairwise _
      rw [List.pairwise_cons]
      refine ⟨fun v hv => ?_, c.ordered⟩
      have := c.entered g v hv
      simpa [htime] using this
  | exit r l hs hr =>
    have htime : a i < t := c.entered g (i,r) (by simp [hs])
    constructor
    · intro j hj
      have hn : j ≠ i := by rintro rfl; omega
      simpa [pop, Function.update_of_ne hn] using c.waiting j (by omega)
    · intro j p hp
      by_cases e : j = i
      · subst j
        have he : t = p := by simpa [pop] using hp
        omega
      · have h := c.timed j p (by simpa [pop, Function.update_of_ne e] using hp)
        omega
    · intro j p hp
      by_cases e : j = i
      · subst j
        have he : t = p := by simpa [pop] using hp
        simpa [← he] using hi
      · exact c.colored j p (by simpa [pop, Function.update_of_ne e] using hp)
    · have h := c.ordered
      rw [hs, List.pairwise_cons] at h
      exact (by simpa [pop, hs] using h.2)
  | collect r l hs hr =>
    refine ⟨fun j hj => c.waiting j (by omega), ?_, c.colored, ?_⟩
    · intro j p hp
      have h := c.timed j p hp
      omega
    · have h := c.ordered
      rw [hs, List.pairwise_cons] at h
      simpa [replace, hs, List.pairwise_cons] using h
  | idle ha ht =>
    refine ⟨fun j hj => c.waiting j (by omega), ?_, c.colored, c.ordered⟩
    intro j p hp
    have h := c.timed j p hp
    omega

theorem clock_scan {q : ι → ℕ} {w : ℕ → ι} {a : ι → ℕ} {t : ℕ} {s : State ι}
    (c : Clock w a t s) (g : Good q s) (d : ℕ) :
    Clock w a (t+d) (scan q w t d s) := by
  induction d with
  | zero => simpa using c
  | succ d ih =>
    rw [scan_succ, Nat.add_succ]
    exact clock_step ih (scan_good g w t d)

def stateAt (q : ι → ℕ) (w : ℕ → ι) (a : ι → ℕ) (t : ℕ) : State ι :=
  scan q w 0 t (init a)

theorem at_succ (q : ι → ℕ) (w : ℕ → ι) (a : ι → ℕ) (t : ℕ) :
    stateAt q w a (t+1) = step q (w t) t (stateAt q w a t) := by
  simpa [stateAt] using scan_succ q w 0 t (init a)

theorem at_split (q : ι → ℕ) (w : ℕ → ι) (a : ι → ℕ) (t d : ℕ) :
    stateAt q w a (t+d) = scan q w t d (stateAt q w a t) := by
  simpa [stateAt] using scan_split q w 0 t d (init a)

theorem at_clock (q : ι → ℕ) (w : ℕ → ι) {a : ι → ℕ} (ha : ∀ i, w (a i) = i) (t : ℕ) :
    Clock w a t (stateAt q w a t) := by
  simpa [stateAt] using clock_scan (clock_init w ha) (good_init q a) t

theorem at_good (q : ι → ℕ) (w : ℕ → ι) (a : ι → ℕ) (t : ℕ) :
    Good q (stateAt q w a t) := scan_good (good_init q a) w 0 t


theorem state_ext {s u : State ι} (hs : s.stack = u.stack) (hm : ∀ i, s.mark i = u.mark i) :
    s = u := by
  cases s
  cases u
  simp_all [funext_iff, State.mk.injEq]

-- The part of a run due to arrivals at or after a given time evolves on its own.
def frame (a : ι → ℕ) (p : ℕ) (s : State ι) : State ι :=
  ⟨s.stack.takeWhile (fun v => decide (p ≤ a v.1)), fun i =>
    if p ≤ a i then s.mark i else some (a i)⟩

theorem step_idle {q : ι → ℕ} {i : ι} {p : ℕ} {s : State ι}
    (ha : ¬ (s.mark i = some p ∧ 1 < q i)) (ht : ¬ top s i) :
    step q i p s = s := by
  cases hs : s.stack with
  | nil => simp [spin, ha, hs]
  | cons v l =>
    rcases v with ⟨j,r⟩
    have hj : i ≠ j := by
      rintro rfl
      exact ht (by simp [top, hs])
    simp [spin, ha, hs, hj]

theorem step_head {q : ι → ℕ} {i : ι} {p r : ℕ} {s : State ι} {l : List (ι × ℕ)}
    (hm : s.mark i = none) (hs : s.stack = (i,r) :: l) :
    step q i p s = if r+1 = q i then pop s i p else replace s i (r+1) := by
  simp [spin, hm, hs]

theorem top_frame {a : ι → ℕ} {p : ℕ} {s : State ι} {i : ι} (hi : p ≤ a i) :
    top (frame a p s) i ↔ top s i := by
  cases hs : s.stack with
  | nil => simp [top, frame, hs]
  | cons v l =>
    rcases v with ⟨j,r⟩
    by_cases e : i = j
    · subst j; simp [top, frame, hs, List.takeWhile_cons, hi]
    · simp [top, frame, hs, List.takeWhile_cons, e, Ne.symm e]
      split <;> simp [Ne.symm e]

theorem takeWhile_early {a : ι → ℕ} {p : ℕ} {l : List (ι × ℕ)}
    (h : ∀ v ∈ l, a v.1 < p) :
    l.takeWhile (fun v => decide (p ≤ a v.1)) = [] := by
  cases l with
  | nil => rfl
  | cons v l =>
    have hv : ¬ p ≤ a v.1 := Nat.not_le_of_gt (h v (by simp))
    simp [List.takeWhile_cons, hv]

theorem frame_mark_update {a : ι → ℕ} {p : ℕ} {s : State ι} {i : ι} {v : Option ℕ}
    (hi : p ≤ a i) :
    (fun j => if p ≤ a j then Function.update s.mark i v j else some (a j)) =
      Function.update (frame a p s).mark i v := by
  funext j
  by_cases e : j = i
  · subst j; simp [hi, frame]
  · simp [Function.update_of_ne e, frame]

theorem frame_step {q : ι → ℕ} {w : ℕ → ι} {a : ι → ℕ} {p t : ℕ} {s : State ι}
    (hp : p ≤ t) (c : Clock w a t s) (g : Good q s) :
    frame a p (step q (w t) t s) = step q (w t) t (frame a p s) := by
  let i := w t
  change frame a p (step q i t s) = step q i t (frame a p s)
  have hm : (frame a p s).mark i = if p ≤ a i then s.mark i else some (a i) := rfl
  by_cases hi : p ≤ a i
  · rw [if_pos hi] at hm
    by_cases ha : s.mark i = some t ∧ 1 < q i
    · simp only [step, spin, ha, hm, if_pos, Bool.true_eq]
      apply state_ext
      · simp [frame, push, List.takeWhile_cons, hi]
      · exact congrFun (frame_mark_update (s := s) (v := none) hi)
    · by_cases ht : top s i
      · obtain ⟨r,l,hs⟩ : ∃ r l, s.stack = (i,r) :: l := by
          cases he : s.stack with
          | nil => simp [top, he] at ht
          | cons v l =>
            rcases v with ⟨j,r⟩
            have e : j = i := by simpa [top, he] using ht
            subst j
            exact ⟨r,l,rfl⟩
        have hnone := (top_good g hs).1
        have hsf : (frame a p s).stack =
            (i,r) :: l.takeWhile (fun v => decide (p ≤ a v.1)) := by
          simp [frame, hs, List.takeWhile_cons, hi]
        rw [step_head hnone hs, step_head (hm.trans hnone) hsf]
        split_ifs
        · apply state_ext
          · simp [frame, pop, hs, List.takeWhile_cons, hi]
          · exact congrFun (frame_mark_update (s := s) (v := some t) hi)
        · apply state_ext
          · simp [frame, replace, hs, List.takeWhile_cons, hi]
          · intro j; rfl
      · rw [step_idle ha ht, step_idle (by simpa [hm] using ha)
          (fun h => ht ((top_frame hi).1 h))]
  · rw [if_neg hi] at hm
    have hmk : a i ≠ t := by omega
    have hnf : ¬ top (frame a p s) i := by
      cases hs : s.stack with
      | nil => simp [frame,top,hs]
      | cons v l =>
        rcases v with ⟨j,r⟩
        by_cases e : j = i
        · subst j
          simp [frame,top,hs,List.takeWhile_cons,hi]
        · simp only [frame,top,hs,List.takeWhile_cons]
          split <;> simp [e]
    rw [step_idle (by simp [hm, hmk]) hnf]
    have hg : ¬ (s.mark i = some t ∧ 1 < q i) := fun e => hmk (c.activates e.1)
    by_cases ht : top s i
    · obtain ⟨r,l,hs⟩ : ∃ r l, s.stack = (i,r) :: l := by
        cases he : s.stack with
        | nil => simp [top, he] at ht
        | cons v l =>
          rcases v with ⟨j,r⟩
          have e : j = i := by simpa [top, he] using ht
          subst j
          exact ⟨r,l,rfl⟩
      have hearly : l.takeWhile (fun v => decide (p ≤ a v.1)) = [] := by
        have ho := c.ordered
        rw [hs,List.pairwise_cons] at ho
        apply takeWhile_early
        intro v hv
        have hv' : a v.1 < a i := ho.1 v hv
        omega
      rw [step_head (top_good g hs).1 hs]
      split_ifs
      · apply state_ext
        · simp [frame, pop, hs, List.takeWhile_cons, hi, hearly]
        · intro j
          by_cases e : j = i
          · subst j; simp [frame, hi]
          · simp [frame, pop, Function.update_of_ne e]
      · apply state_ext
        · simp [frame, replace, hs, List.takeWhile_cons, hi]
        · intro j; rfl
    · rw [step_idle hg ht]

theorem frame_initial {q : ι → ℕ} {w : ℕ → ι} {a : ι → ℕ} {t : ℕ} {s : State ι}
    (c : Clock w a t s) (g : Good q s) : frame a t s = init a := by
  apply state_ext
  · exact takeWhile_early (c.entered g)
  · intro i
    by_cases h : t ≤ a i
    · simp [frame, init, h, c.waiting i h]
    · simp [frame, init, h]

theorem frame_read (q : ι → ℕ) (w : ℕ → ι) {a : ι → ℕ} (ha : ∀ i, w (a i) = i)
    (p d : ℕ) :
    frame a p (stateAt q w a (p+d)) = scan q w p d (init a) := by
  induction d with
  | zero => simpa using frame_initial (at_clock q w ha p) (at_good q w a p)
  | succ d ih =>
    rw [Nat.add_succ, at_succ, frame_step (by omega) (at_clock q w ha _) (at_good q w a _),
      ih, scan_succ]

theorem past_step {q : ι → ℕ} {s : State ι} (g : Good q s)
    {i j : ι} {t p : ℕ} (h : p < t) :
    (step q i t s).mark j = some p ↔ s.mark j = some p := by
  have hm := move_step q i t s
  generalize step q i t s = u at hm ⊢
  cases hm with
  | enter e _ =>
    by_cases en : j = i
    · subst j; simp [push, e, show t ≠ p by omega]
    · simp [push, Function.update_of_ne en]
  | exit r l hs _ =>
    by_cases en : j = i
    · subst j; simp [pop, (top_good g hs).1, show t ≠ p by omega]
    · simp [pop, Function.update_of_ne en]
  | collect => rfl
  | idle => rfl

theorem past_at (q : ι → ℕ) (w : ℕ → ι) (a : ι → ℕ) {j : ι} {t p L : ℕ}
    (h : p < t) (ht : t ≤ L) :
    (stateAt q w a L).mark j = some p ↔ (stateAt q w a t).mark j = some p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, at_succ, past_step (at_good q w a _) (show p < t+d by omega), ih]

theorem frame_final {w : ℕ → ι} {a : ι → ℕ} {s : State ι} {t r : ℕ}
    {i : ι} {l : List (ι × ℕ)} (c : Clock w a t s) (hs : s.stack = (i,r) :: l) :
    (frame a (a i) s).stack = [(i,r)] := by
  have ho := c.ordered
  rw [hs,List.pairwise_cons] at ho
  have e : l.takeWhile (fun v => decide (a i ≤ a v.1)) = [] :=
    takeWhile_early ho.1
  simp [frame, hs, List.takeWhile_cons, e]

-- An equal final frame determines the arrival times by running the scan backwards.
theorem frame_final_inj (q : ι → ℕ) (w : ℕ → ι) {a b : ι → ℕ}
    (ha : ∀ i, w (a i) = i) (hb : ∀ i, w (b i) = i)
    {L : ℕ} {i : ι} {r r' : ℕ} {l l' : List (ι × ℕ)}
    (hs : (stateAt q w a L).stack = (i,r) :: l)
    (hs' : (stateAt q w b L).stack = (i,r') :: l')
    (he : frame a (a i) (stateAt q w a L) = frame b (b i) (stateAt q w b L)) :
    a = b := by
  have hap : a i < L := (at_clock q w ha L).entered (at_good q w a L) (i,r) (by simp [hs])
  have hbp : b i < L := (at_clock q w hb L).entered (at_good q w b L) (i,r') (by simp [hs'])
  have no_lt {x y : ι → ℕ} {rx ry : ℕ} {lx ly : List (ι × ℕ)}
      (hx : ∀ j, w (x j) = j) (hy : ∀ j, w (y j) = j)
      (hxs : (stateAt q w x L).stack = (i,rx) :: lx)
      (hys : (stateAt q w y L).stack = (i,ry) :: ly)
      (hf : frame x (x i) (stateAt q w x L) = frame y (y i) (stateAt q w y L))
      (hyl : y i < L) : ¬ x i < y i := by
    intro hlt
    have hxLt : x i ≤ y i := hlt.le
    have eqX : x i + (y i - x i) = y i := by omega
    have eqY : y i + (L - y i) = L := by omega
    have eqXY : x i + ((y i-x i)+(L-y i)) = L := by omega
    have e1 := frame_read q w hx (x i) ((y i-x i)+(L-y i))
    have e2 := frame_read q w hy (y i) (L-y i)
    rw [eqXY, scan_split, eqX, ← frame_read q w hx, eqX] at e1
    rw [eqY] at e2
    have eff := scan_inj (show Good q (frame x (x i) (stateAt q w x (y i))) by
      rw [← eqX, frame_read q w hx]
      exact scan_good (good_init q x) _ _ _)
      (good_init q y) w (y i) (L-y i) (e1.symm.trans (hf.trans e2))
    have em : (stateAt q w x (y i)).mark i = some (y i) := by
      have ee := congrArg (fun s : State ι => s.mark i) eff
      simpa [frame, init] using ee
    exact (Nat.ne_of_lt hlt) ((at_clock q w hx (y i)).activates em)
  have hab : a i = b i := le_antisymm (le_of_not_gt (no_lt hb ha hs' hs he.symm hap))
    (le_of_not_gt (no_lt ha hb hs hs' he hbp))
  have h1 := frame_read q w ha (a i) (L - a i)
  have h2 := frame_read q w hb (b i) (L - b i)
  rw [show a i + (L-a i) = L by omega] at h1
  rw [show b i + (L-b i) = L by omega] at h2
  rw [← hab] at h2 he
  have e := scan_inj (good_init q a) (good_init q b) w (a i) (L-a i)
    (h1.symm.trans (he.trans h2))
  funext j
  exact Option.some.inj (congrArg (fun s : State ι => s.mark j) e)

end CakeLifo

namespace CakeLifo

structure Beads (n N L : ℕ) (w : ℕ → Fin n) where
  pos : Fin n → Fin N → ℕ
  bound : ∀ i r, pos i r < L
  color : ∀ i r, w (pos i r) = i
  inj : ∀ i, Function.Injective (pos i)
  cover : ∀ t, t < L → ∃ r, pos (w t) r = t

variable {n N L : ℕ} {w : ℕ → Fin n}

noncomputable def Beads.rank (b : Beads n N L w) {t : ℕ} (ht : t < L) : Fin N :=
  (b.cover t ht).choose

theorem Beads.rank_spec (b : Beads n N L w) {t : ℕ} (ht : t < L) :
    b.pos (w t) (b.rank ht) = t :=
  (b.cover t ht).choose_spec

abbrev Beads.arrival (b : Beads n N L w) (A : Fin n → Fin N) (i : Fin n) :=
  b.pos i (A i)

structure Failure (q : Fin n → ℕ) (w : ℕ → Fin n) (a : Fin n → ℕ) (L : ℕ) where
  topAgent : Fin n
  paid : ℕ
  tail : List (Fin n × ℕ)
  shape : (stateAt q w a L).stack = (topAgent, paid) :: tail

theorem frame_has_mark {q : Fin n → ℕ} {a : Fin n → ℕ}
    (ha : ∀ j, w (a j) = j) (hL : ∀ j, a j < L)
    {i : Fin n} {r : ℕ} {l : List (Fin n × ℕ)}
    (hs : (stateAt q w a L).stack = (i,r) :: l)
    {j : Fin n} (hj : j ≠ i) :
    ∃ p, p < L ∧ w p = j ∧ (frame a (a i) (stateAt q w a L)).mark j = some p := by
  by_cases h : a i ≤ a j
  · have g := at_good q w a L
    have c := at_clock q w ha L
    have hm : (stateAt q w a L).mark j ≠ none := by
      intro e
      obtain ⟨⟨k,s⟩, hk, eq⟩ := List.mem_map.mp ((g.2.1 j).1 e)
      change k = j at eq
      subst k
      rw [hs, List.mem_cons] at hk
      rcases hk with hk | hk
      · exact hj (congrArg Prod.fst hk)
      · have ho := c.ordered
        rw [hs, List.pairwise_cons] at ho
        exact (Nat.not_lt_of_ge h) (ho.1 _ hk)
    cases hp : (stateAt q w a L).mark j with
    | none => exact (hm hp).elim
    | some p =>
      refine ⟨p, ?_, c.colored j p hp, by simpa [frame, h] using hp⟩
      rcases c.timed j p hp with hp' | hp'
      · simpa [hp'] using hL j
      · exact hp'.2
  · exact ⟨a j, hL j, ha j, by simp [frame, h]⟩

abbrev Others (i : Fin n) := {j : Fin n // j ≠ i}

abbrev FailCode (N : ℕ) (q : Fin n → ℕ) :=
  Σ i : Fin n, Fin (q i - 1) × (Others i → Fin N)

noncomputable def otherMark (b : Beads n N L w) {q : Fin n → ℕ}
    {A : Fin n → Fin N} (F : Failure q w (b.arrival A) L) (j : Others F.topAgent) : ℕ :=
  (frame_has_mark (fun k => b.color k (A k)) (fun k => b.bound k (A k)) F.shape j.2).choose

theorem otherMark_spec (b : Beads n N L w) {q : Fin n → ℕ}
    {A : Fin n → Fin N} (F : Failure q w (b.arrival A) L) (j : Others F.topAgent) :
    otherMark b F j < L ∧ w (otherMark b F j) = j ∧
      (frame (b.arrival A) (b.arrival A F.topAgent) (stateAt q w (b.arrival A) L)).mark j =
        some (otherMark b F j) :=
  (frame_has_mark (fun k => b.color k (A k)) (fun k => b.bound k (A k)) F.shape j.2).choose_spec

noncomputable def encode (b : Beads n N L w) {q : Fin n → ℕ} {A : Fin n → Fin N}
    (F : Failure q w (b.arrival A) L) : FailCode N q :=
  ⟨F.topAgent, ⟨F.paid - 1, by
    have h := (top_good (at_good q w (b.arrival A) L) F.shape).2
    omega⟩, fun j => b.rank (otherMark_spec b F j).1⟩

theorem encode_inj (b : Beads n N L w) {q : Fin n → ℕ} {A B : Fin n → Fin N}
    (F : Failure q w (b.arrival A) L) (G : Failure q w (b.arrival B) L)
    (h : encode b F = encode b G) : A = B := by
  obtain ⟨i,r,l,hs⟩ := F
  obtain ⟨j,s,m,ht⟩ := G
  have hi : i = j := congrArg Sigma.fst h
  subst j
  let F : Failure q w (b.arrival A) L := ⟨i,r,l,hs⟩
  let G : Failure q w (b.arrival B) L := ⟨i,s,m,ht⟩
  have hdata :
      ((encode b F).2 : Fin (q i - 1) × (Others i → Fin N)) = (encode b G).2 :=
    Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq
  have hr : r = s := by
    have e := congrArg (fun x : Fin (q i - 1) × (Others i → Fin N) => x.1.val) hdata
    change r - 1 = s - 1 at e
    have ha := (top_good (at_good q w (b.arrival A) L) hs).2
    have hb := (top_good (at_good q w (b.arrival B) L) ht).2
    omega
  have hab := frame_final_inj q w (fun k => b.color k (A k)) (fun k => b.color k (B k)) hs ht
    (by
      apply state_ext
      · rw [frame_final (at_clock q w (fun k => b.color k (A k)) L) hs,
          frame_final (at_clock q w (fun k => b.color k (B k)) L) ht, hr]
      · intro j
        by_cases hj : j = i
        · subst j
          simp [frame, (top_good (at_good q w (b.arrival A) L) hs).1,
            (top_good (at_good q w (b.arrival B) L) ht).1]
        · let u : Others i := ⟨j,hj⟩
          have f := otherMark_spec b F u
          have g := otherMark_spec b G u
          have e := congrArg (fun x : Fin (q i - 1) × (Others i → Fin N) => x.2 u) hdata
          change b.rank f.1 = b.rank g.1 at e
          have ef := b.rank_spec f.1
          have eg := b.rank_spec g.1
          have ef' := (congrArg (fun k => b.pos k (b.rank f.1)) f.2.1).symm.trans ef
          have eg' := (congrArg (fun k => b.pos k (b.rank g.1)) g.2.1).symm.trans eg
          exact f.2.2.trans ((congrArg some (ef'.symm.trans
            ((congrArg (b.pos j) e).trans eg'))).trans g.2.2.symm))
  funext j
  exact b.inj j (congrFun hab j)

-- Count failed arrivals by the top agent, its positive incomplete count, and the other marks.
theorem exists_empty (b : Beads n N L w) (hn : 0 < n) (hN : 0 < N)
    (q : Fin n → ℕ) (hq : ∑ i, q i ≤ N) :
    ∃ A : Fin n → Fin N, (stateAt q w (b.arrival A) L).stack = [] := by
  classical
  by_contra! h
  have hf (A : Fin n → Fin N) : Nonempty (Failure q w (b.arrival A) L) := by
    cases e : (stateAt q w (b.arrival A) L).stack with
    | nil => exact (h A e).elim
    | cons v l => exact ⟨⟨v.1, v.2, l, by simpa using e⟩⟩
  let f (A : Fin n → Fin N) := encode b (Classical.choice (hf A))
  have hc := Fintype.card_le_of_injective f (fun _ _ h => encode_inj b _ _ h)
  have ho (i : Fin n) : Fintype.card (Others i) = n - 1 := by
    rw [Fintype.card_subtype_compl (fun j : Fin n => j = i)]
    simp
  have hsum : (∑ i : Fin n, (q i - 1)) < N := by
    by_cases hp : ∃ i, 0 < q i
    · obtain ⟨i,hi⟩ := hp
      exact (Finset.sum_lt_sum (fun j _ => Nat.sub_le (q j) 1)
        ⟨i, Finset.mem_univ _, by omega⟩).trans_le hq
    · have e (j : Fin n) : q j = 0 := Nat.eq_zero_of_not_pos (fun hj => hp ⟨j,hj⟩)
      simpa [e] using hN
  simp only [FailCode, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, ho] at hc
  rw [← Finset.sum_mul] at hc
  have ep : N ^ n = N * N ^ (n-1) := by
    calc
      _ = N ^ (n-1+1) := congrArg (N ^ ·) (by omega)
      _ = _ := pow_succ' _ _
  rw [ep] at hc
  exact (not_lt_of_ge hc) (Nat.mul_lt_mul_of_pos_right hsum (pow_pos hN (n-1)))

end CakeLifo

namespace CakeLifo

variable {n N L : ℕ} {w : ℕ → Fin n} {q : Fin n → ℕ} {a : Fin n → ℕ}

def arriving (q : Fin n → ℕ) (w : ℕ → Fin n) (a : Fin n → ℕ) (t : ℕ) : Prop :=
  a (w t) = t ∧ 0 < q (w t)

instance : Decidable (arriving q w a t) := inferInstanceAs (Decidable (_ ∧ _))

theorem served_iff (ha : ∀ j, w (a j) = j) (t : ℕ) :
    served q (w t) t (stateAt q w a t) ↔ arriving q w a t ∨ top (stateAt q w a t) (w t) := by
  have c := at_clock q w ha t
  refine or_congr (and_congr_left' ?_) Iff.rfl
  change (stateAt q w a t).mark (w t) = some t ↔ a (w t) = t
  exact ⟨c.activates, fun h => (c.waiting (w t) (by omega)).trans (congrArg some h)⟩

theorem lookup_none {i : Fin n} {l : List (Fin n × ℕ)}
    (h : i ∉ l.map Prod.fst) : l.lookup i = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  have hn : i ≠ p.1 := fun e => h (e ▸ List.mem_map_of_mem hp)
  simpa using hn

-- An arrived agent has been paid either the count on the stack or its full quota.
def credit (q : Fin n → ℕ) (a : Fin n → ℕ) (t : ℕ) (s : State (Fin n)) (j : Fin n) :=
  if t ≤ a j then 0 else (s.stack.lookup j).getD (q j)

theorem credit_step {t : ℕ} {s : State (Fin n)}
    (ha : ∀ j, w (a j) = j) (c : Clock w a t s) (g : Good q s) (j : Fin n) :
    credit q a (t+1) (step q (w t) t s) j =
      credit q a t s j + if w t = j ∧ served q (w t) t s then 1 else 0 := by
  generalize he : w t = i
  have mv := move_step q i t s
  generalize step q i t s = u at mv ⊢
  by_cases hji : j = i
  · subst j
    simp only [true_and, true_iff, eq_self]
    cases mv with
    | enter hm hq =>
      have e := c.activates hm
      have hn : ¬ t+1 ≤ a i := by omega
      have ht : t ≤ a i := by omega
      simp [credit, ht, hn, push, List.lookup_cons, served, hm, show 0 < q i by omega]
    | exit r l hs hr =>
      have ent : a i < t := c.entered g (i,r) (by simp [hs])
      have nd := g.1
      rw [hs, List.map_cons, List.nodup_cons] at nd
      have hnone := lookup_none nd.1
      simpa [credit, show ¬ t ≤ a i by omega, show ¬ t+1 ≤ a i by omega,
        hs, pop, hnone, List.lookup_cons, served] using hr.symm
    | collect r l hs hr =>
      have ent : a i < t := c.entered g (i,r) (by simp [hs])
      simp [credit, show ¬ t ≤ a i by omega, show ¬ t+1 ≤ a i by omega,
        hs, replace, List.lookup_cons, served]
    | idle hm ht =>
      change ¬ (s.stack.head?.map Prod.fst = some i) at ht
      by_cases e : a i = t
      · have hn := c.waiting i (by omega)
        rw [e] at hn
        have hq : q i ≤ 1 := by
          by_contra! h
          exact hm ⟨hn, h⟩
        have hl : s.stack.lookup i = none := lookup_none
          (fun h => by simpa [hn] using (g.2.1 i).2 h)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with h | h <;>
          simp [credit, e, hl, h, served, hn, ht]
      · have hh : ¬ (s.mark i = some t ∧ 0 < q i) := fun h => e (c.activates h.1)
        have htime : (t+1 ≤ a i) ↔ (t ≤ a i) := by omega
        simp [credit, htime, served, hh, ht]
  · have heq : a j ≠ t := fun e => hji ((ha j).symm.trans ((congrArg w e).trans he))
    have htime : (t+1 ≤ a j) ↔ (t ≤ a j) := by omega
    have hne : i ≠ j := Ne.symm hji
    have hc : u.stack.lookup j = s.stack.lookup j := by
      cases mv with
      | enter hm hq => simp [push, List.lookup_cons, beq_false_of_ne hji]
      | exit r l hs hr => simp [pop, hs, List.lookup_cons, beq_false_of_ne hji]
      | collect r l hs hr => simp [replace, hs, List.lookup_cons, beq_false_of_ne hji]
      | idle hm ht => rfl
    simp [credit, htime, hc, hne]

theorem service_count (ha : ∀ j, w (a j) = j) (j : Fin n) (t : ℕ) :
    (∑ p ∈ Finset.range t,
      if w p = j ∧ served q (w p) p (stateAt q w a p) then 1 else 0) =
        credit q a t (stateAt q w a t) j := by
  induction t with
  | zero => simp [credit]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, at_succ, credit_step ha (at_clock q w ha t) (at_good q w a t)]

def retained (b : Beads n N L w) (q : Fin n → ℕ) (A : Fin n → Fin N) (i : Fin n) :
    Finset (Fin N) :=
  Finset.univ.filter fun r => served q (w (b.pos i r)) (b.pos i r)
    (stateAt q w (b.arrival A) (b.pos i r))

theorem retained_card (b : Beads n N L w) (A : Fin n → Fin N)
    (h : (stateAt q w (b.arrival A) L).stack = []) (i : Fin n) :
    (retained b q A i).card = q i := by
  have he := service_count (q := q) (a := b.arrival A) (fun j => b.color j (A j)) i L
  rw [Finset.sum_boole] at he
  simp only [Nat.cast_id, credit, h, List.lookup, Option.getD_none,
    if_neg (Nat.not_le_of_gt (b.bound i (A i)))] at he
  refine Eq.trans ?_ he
  apply Finset.card_bij (fun r _ => b.pos i r)
  · intro r hr
    simp only [retained, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simpa [b.bound, b.color] using hr
  · intro r _ s _ eq
    exact b.inj i eq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨r,hr⟩ := b.cover p hp.1
    have e : b.pos i r = p := hp.2.1 ▸ hr
    refine ⟨r, ?_, e⟩
    simp [retained, e, hp.2.2]

end CakeLifo

namespace CakeLifo

variable {n : ℕ} (q : Fin n → ℕ) (w : ℕ → Fin n) (a : Fin n → ℕ)

def headColor (s : State (Fin n)) : Option (Fin n) := s.stack.head?.map Prod.fst

def palette (t : ℕ) : Option (Fin n) :=
  if arriving q w a t then some (w t) else headColor (stateAt q w a t)

abbrev Paint (n : ℕ) := ℕ × Fin n

def flash (k : ℕ) (o : Option (Fin n)) : List (Paint n) := o.toList.map (fun i => (k,i))

def before (t : ℕ) : List (Paint n) :=
  flash (2*t) (if arriving q w a t then some (w t) else none)

def after (t : ℕ) : List (Paint n) :=
  let h := headColor (stateAt q w a (t+1))
  flash (2*t+1) (if h = palette q w a t then none else h)

-- Two ordered slots per bead allow a new color before service and restoration after service.
def trace : ℕ → List (Paint n)
  | 0 => []
  | t+1 => (trace t ++ before q w a t) ++ after q w a t

def act (t : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin n => a j < t ∧ 0 < q j).card

theorem act_succ (ha : ∀ j, w (a j) = j) (t : ℕ) :
    act q a (t+1) = act q a t + if arriving q w a t then 1 else 0 := by
  let S (k : ℕ) := Finset.univ.filter fun j : Fin n => a j < k ∧ 0 < q j
  have hm (j : Fin n) (h : a j = t) : j = w t := (ha j).symm.trans (congrArg w h)
  by_cases he : arriving q w a t
  · have hset : S (t+1) = insert (w t) (S t) := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases h' : a j < t
        · exact Or.inr ⟨h',h.2⟩
        · exact Or.inl (hm j (by omega))
      · rintro (rfl | h)
        · exact ⟨by have := he.1; omega, he.2⟩
        · exact ⟨by omega, h.2⟩
    have hn : w t ∉ S t := by
      simp [S, he.1]
    simpa [act, he, S] using (show (S (t+1)).card = (S t).card + 1 by
      rw [hset, Finset.card_insert_of_notMem hn])
  · have hset : S (t+1) = S t := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        refine ⟨?_, h.2⟩
        by_contra! hh
        have e : a j = t := by omega
        have ej := hm j e
        exact he (by simpa [arriving, ← ej] using And.intro e h.2)
      · exact fun h => ⟨by omega, h.2⟩
    simpa [act, he, S] using congrArg Finset.card hset

def creditGap (k : ℕ) (s : State (Fin n)) : ℕ :=
  if s.stack = [] ∧ 0 < k then 1 else 0

theorem paint_step (ha : ∀ j, w (a j) = j) (t k : ℕ) :
    (before q w a t).length + (after q w a t).length +
        (stateAt q w a (t+1)).stack.length +
        creditGap (k + (if arriving q w a t then 1 else 0)) (stateAt q w a (t+1)) ≤
      (stateAt q w a t).stack.length + creditGap k (stateAt q w a t) +
        2 * (if arriving q w a t then 1 else 0) := by
  have c := at_clock q w ha t
  have g := at_good q w a t
  unfold before after palette
  rw [at_succ]
  generalize stateAt q w a t = s at c g ⊢
  have mv := move_step q (w t) t s
  generalize step q (w t) t s = u at mv ⊢
  cases mv with
  | enter hm hq =>
    have hnew : arriving q w a t := ⟨c.activates hm, by omega⟩
    simp [hnew, flash, headColor, push, creditGap]
    split <;> omega
  | exit r l hs hr =>
    have ht : a (w t) < t := c.entered g (w t,r) (by simp [hs])
    have hnew : ¬ arriving q w a t := fun e => (Nat.ne_of_lt ht) e.1
    cases l with
    | nil =>
      simp [hnew, hs, pop, flash, headColor, creditGap]
      split <;> omega
    | cons b l =>
      by_cases hb : b.1 = w t <;> simp [hnew, hs, pop, flash, headColor, creditGap, hb] <;> omega
  | collect r l hs hr =>
    have ht : a (w t) < t := c.entered g (w t,r) (by simp [hs])
    have hnew : ¬ arriving q w a t := fun e => (Nat.ne_of_lt ht) e.1
    simp [hnew, hs, flash, headColor, replace, creditGap]
  | idle hm ht =>
    by_cases hnew : arriving q w a t
    · cases hs : s.stack with
      | nil =>
        simp [hnew, hs, headColor, flash, creditGap]
      | cons b l =>
        by_cases hb : b.1 = w t <;> simp [hnew, hs, flash, headColor, creditGap, hb] <;> omega
    · simp [hnew, flash]

-- Reserve one update when the stack empties, giving at most two updates per arrival minus one.
theorem trace_budget (ha : ∀ j, w (a j) = j) (t : ℕ) :
    (trace q w a t).length + (stateAt q w a t).stack.length +
      creditGap (act q a t) (stateAt q w a t) ≤ 2 * act q a t := by
  induction t with
  | zero => simp [trace, stateAt, init, act, creditGap]
  | succ t ih =>
    have h := paint_step q w a ha t (act q a t)
    simp only [trace, List.length_append, act_succ q w a ha]
    omega

theorem trace_length (ha : ∀ j, w (a j) = j) {L : ℕ}
    (hL : (stateAt q w a L).stack = []) :
    (trace q w a L).length ≤ 2*n-1 := by
  have h := trace_budget q w a ha L
  have hb : act q a L ≤ n := by
    simpa [act] using Finset.card_le_univ (Finset.univ.filter fun j : Fin n => a j < L ∧ 0 < q j)
  simp only [hL, List.length_nil, Nat.add_zero, creditGap, true_and] at h
  split at h <;> omega

def lastColor (l : List (Paint n)) : Option (Fin n) := l.getLast?.map Prod.snd

theorem last_append (l r : List (Paint n)) :
    lastColor (l ++ r) = (lastColor r).or (lastColor l) := by
  simp only [lastColor, List.getLast?_append]
  cases r.getLast? <;> rfl

@[simp] theorem last_flash (k : ℕ) (o : Option (Fin n)) :
    lastColor (flash k o) = o := by
  cases o <;> rfl

theorem mid_color {t : ℕ} {i : Fin n}
    (h : ∀ j, headColor (stateAt q w a t) = some j → lastColor (trace q w a t) = some j)
    (hp : palette q w a t = some i) :
    lastColor (trace q w a t ++ before q w a t) = some i := by
  by_cases ha : arriving q w a t
  · simpa [palette, ha, before, last_append, Option.or] using hp
  · simpa [ha, before, last_append, Option.or] using h i (by simpa [palette, ha] using hp)

theorem trace_head (t : ℕ) {i : Fin n} (hi : headColor (stateAt q w a t) = some i) :
    lastColor (trace q w a t) = some i := by
  induction t generalizing i with
  | zero => simp [headColor, stateAt, init] at hi
  | succ t ih =>
    rw [trace, last_append]
    simp only [after, last_flash, hi]
    split
    · rename_i hp
      exact mid_color q w a (fun _ => ih) hp.symm
    · rfl

theorem trace_served (ha : ∀ j, w (a j) = j) {t : ℕ}
    (hs : served q (w t) t (stateAt q w a t)) :
    lastColor (trace q w a t ++ before q w a t) = some (w t) := by
  apply mid_color q w a (fun _ => trace_head q w a _)
  by_cases h : arriving q w a t
  · simp [palette, h]
  · rcases (served_iff ha t).mp hs with h' | h'
    · exact (h h').elim
    · simpa [palette, h, top, headColor] using h'

theorem flash_key {k : ℕ} {o : Option (Fin n)} {e : Paint n}
    (h : e ∈ flash k o) : e.1 = k := by
  cases o <;> simp_all [flash]

theorem before_key {t : ℕ} {e : Paint n} (h : e ∈ before q w a t) : e.1 = 2*t :=
  flash_key h

theorem after_key {t : ℕ} {e : Paint n} (h : e ∈ after q w a t) : e.1 = 2*t+1 :=
  flash_key h

theorem flash_order (k : ℕ) (o : Option (Fin n)) :
    (flash k o).Pairwise (fun x y => x.1 < y.1) := by
  cases o <;> simp [flash]

theorem trace_order (t : ℕ) :
    (trace q w a t).Pairwise (fun x y => x.1 < y.1) ∧
      ∀ e ∈ trace q w a t, e.1 < 2*t := by
  induction t with
  | zero => simp [trace]
  | succ t ih =>
    rw [trace, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨⟨ih.1, flash_order _ _, ?_⟩, flash_order _ _, ?_⟩, ?_⟩
    · intro e he f hf
      rw [before_key q w a hf]
      exact ih.2 e he
    · intro e he f hf
      rw [after_key q w a hf]
      rcases List.mem_append.mp he with h | h
      · exact (ih.2 e h).trans (by omega)
      · rw [before_key q w a h]; omega
    · intro e he
      rcases List.mem_append.mp he with h | h
      · rcases List.mem_append.mp h with h | h
        · have := ih.2 e h
          omega
        · rw [before_key q w a h]; omega
      · rw [after_key q w a h]; omega

theorem trace_suffix {p L : ℕ} (hp : p < L) :
    ∃ tail, trace q w a L = (trace q w a p ++ before q w a p) ++ tail ∧
      ∀ e ∈ tail, 2*p < e.1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show p+1 ≤ L by omega)
  clear hp
  induction d with
  | zero =>
    exact ⟨after q w a p, rfl, fun e he => by rw [after_key q w a he]; omega⟩
  | succ d ih =>
    obtain ⟨tail, htail, hkey⟩ := ih
    let t := p+1+d
    refine ⟨(tail ++ before q w a t) ++ after q w a t, ?_, ?_⟩
    · change trace q w a (t+1) = _
      rw [trace, show trace q w a t = _ from htail]
      simp [List.append_assoc]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact hkey e he
        · rw [before_key q w a he]
          dsimp [t]; omega
      · rw [after_key q w a he]
        dsimp [t]; omega

end CakeLifo

theorem OMA.solution : OMA.R_arxiv_1909_07141_R1.H1 := by
  intro n hn N L w hN cnt hw a ha
  let d : Fin n := ⟨0, by omega⟩
  let w' : ℕ → Fin n := fun t => if h : t < L then w ⟨t, h⟩ else d
  let S (i : Fin n) : Finset (Fin L) := Finset.univ.filter fun h : Fin L => w h = i
  have hS (i : Fin n) : (S i).card = N := by
    have heq : S i = Finset.univ.filter fun h : Fin L => h.val < (Fin.last L).val ∧ w h = i := by
      ext h
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
      exact ⟨fun hwi => ⟨h.isLt, hwi⟩, fun hwi => hwi.2⟩
    rw [heq]
    exact hw i
  let emb (i : Fin n) : Fin N ↪o Fin L := (S i).orderEmbOfFin (hS i)
  let b : CakeLifo.Beads n N L w' := {
    pos := fun i r => (emb i r).val
    bound := fun i r => (emb i r).isLt
    color := fun i r => by
      have hmem : emb i r ∈ S i := Finset.orderEmbOfFin_mem (S i) (hS i) r
      have hcol : w (emb i r) = i := (Finset.mem_filter.mp hmem).2
      dsimp only [w']
      rw [dif_pos (emb i r).isLt]
      exact hcol
    inj := fun i r s hrs => (emb i).injective (Fin.ext hrs)
    cover := fun t ht => by
      let h0 : Fin L := ⟨t, ht⟩
      have hmem : h0 ∈ S (w h0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hrange : Set.range (emb (w h0)) = (S (w h0) : Set (Fin L)) :=
        Finset.range_orderEmbOfFin (S (w h0)) (hS (w h0))
      have hmemR : h0 ∈ Set.range (emb (w h0)) := by
        rw [hrange]
        exact Finset.mem_coe.mpr hmem
      obtain ⟨r, hr⟩ := hmemR
      refine ⟨r, ?_⟩
      dsimp only [w']
      rw [dif_pos ht]
      exact congrArg Fin.val hr
  }
  obtain ⟨A, hA⟩ := CakeLifo.exists_empty b (by omega) hN a ha
  let K : ℕ := 2 * n - 2 + 1
  have hK : 2 * n - 1 ≤ K := by dsimp [K]; omega
  let arr := b.arrival A
  have harr : ∀ j, w' (arr j) = j := fun j => b.color j (A j)
  let l := CakeLifo.trace a w' arr L
  have hl_len : l.length ≤ K := (CakeLifo.trace_length a w' arr harr hA).trans hK
  have hl_ord : l.Pairwise (fun x y => x.1 < y.1) := (CakeLifo.trace_order a w' arr L).1
  have hl_bnd : ∀ e ∈ l, e.1 < 2 * L := (CakeLifo.trace_order a w' arr L).2
  let q_val (m : ℕ) : ℕ :=
    if m = 0 then 0 else
      match l[m]? with
      | none => L
      | some e => (e.1 + 1) / 2
  have hq_le (m : ℕ) : q_val m ≤ L := by
    dsimp only [q_val]
    split_ifs with hm
    · exact Nat.zero_le L
    · cases hget : l[m]? with
      | none => exact le_rfl
      | some e =>
        have he : e.1 < 2 * L := hl_bnd e (List.mem_of_getElem? hget)
        dsimp only
        omega
  have hq_mono : Monotone q_val := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · rfl
    · have hj0 : j ≠ 0 := by omega
      by_cases hJ : j < l.length
      · have hI : i < l.length := by omega
        have hkey := hl_ord.rel_get_of_lt (show (⟨i, hI⟩ : Fin l.length) < ⟨j, hJ⟩ from hij)
        by_cases hi0 : i = 0
        · simp only [q_val, if_pos hi0]
          exact Nat.zero_le _
        · have hi_get : l[i]? = some l[i] := List.getElem?_eq_getElem hI
          have hj_get : l[j]? = some l[j] := List.getElem?_eq_getElem hJ
          have hcmp : (l[i].1 + 1) / 2 ≤ (l[j].1 + 1) / 2 :=
            Nat.div_le_div_right (Nat.succ_le_succ (Nat.le_of_lt hkey))
          simpa only [q_val, if_neg hi0, if_neg hj0, hi_get, hj_get] using hcmp
      · have hj_none : l[j]? = none := List.getElem?_eq_none (Nat.le_of_not_gt hJ)
        have hqj : q_val j = L := by simp [q_val, hj0, hj_none]
        rw [hqj]
        exact hq_le i
  let q : Fin (2 * n - 2 + 2) → Fin (L + 1) := fun j => ⟨q_val j.val, Nat.lt_succ_of_le (hq_le j.val)⟩
  let o : Fin (2 * n - 2 + 1) → Fin n := fun j => (l[j.val]?.map Prod.snd).getD d
  have hq_mono_fin : Monotone q := fun i j hij => hq_mono hij
  have hq_zero : q 0 = 0 := by
    apply Fin.ext
    simp [q, q_val]
  have hq_last : q (Fin.last (2 * n - 2 + 1)) = Fin.last L := by
    apply Fin.ext
    have hK0 : 2 * n - 2 + 1 ≠ 0 := by omega
    have hnone : l[2 * n - 2 + 1]? = none := List.getElem?_eq_none hl_len
    simp [q, q_val, Fin.val_last, hK0, hnone]
  have hcover_served : ∀ p < L, CakeLifo.served a (w' p) p (CakeLifo.stateAt a w' arr p) →
      ∃ j : Fin (2 * n - 2 + 1), o j = w' p ∧ (q j.castSucc).val ≤ p ∧ p < (q j.succ).val := by
    intro p hp hs
    let mid := CakeLifo.trace a w' arr p ++ CakeLifo.before a w' arr p
    obtain ⟨tail, htail, hal⟩ := CakeLifo.trace_suffix a w' arr hp
    change l = mid ++ tail at htail
    have hm : CakeLifo.lastColor mid = some (w' p) := CakeLifo.trace_served a w' arr harr hs
    obtain ⟨e, he⟩ : ∃ e, mid.getLast? = some e := by
      cases hk : mid.getLast? with
      | none => simp [CakeLifo.lastColor, hk] at hm
      | some e => exact ⟨e, rfl⟩
    have hc : e.2 = w' p := by simpa [CakeLifo.lastColor, he] using hm
    let k := mid.length - 1
    have hmid : 0 < mid.length := by
      rw [List.length_pos_iff]
      intro h
      simp [h] at he
    have hk : k < mid.length := by dsimp [k]; omega
    have hks : k < 2 * n - 2 + 1 := by
      have hel : l.length = mid.length + tail.length := by simp [htail]
      have hlK : l.length ≤ 2 * n - 2 + 1 := hl_len
      dsimp [k]; omega
    have hcut : l[k]? = some e := by
      rwa [htail, List.getElem?_append_left hk, ← List.getLast?_eq_getElem?]
    have hkey : e.1 ≤ 2 * p := by
      have he' := List.mem_of_getElem? ((List.getLast?_eq_getElem?).symm.trans he)
      rcases List.mem_append.mp he' with h | h
      · exact ((CakeLifo.trace_order a w' arr p).2 e h).le
      · exact (CakeLifo.before_key a w' arr h).le
    refine ⟨⟨k, hks⟩, ?_, ?_, ?_⟩
    · simp [o, hcut, hc]
    · dsimp only [q]
      simp only [Fin.val_castSucc]
      by_cases hk0 : k = 0
      · simp [q_val, hk0]
      · simp only [q_val, if_neg hk0, hcut]
        omega
    · dsimp only [q]
      simp only [Fin.val_succ]
      have hk1 : k + 1 ≠ 0 := by omega
      have hnext : k + 1 = mid.length := by dsimp [k]; omega
      have hget_next : l[k + 1]? = tail[0]? := by
        rw [htail, hnext, List.getElem?_append_right le_rfl, Nat.sub_self]
      simp only [q_val, if_neg hk1, hget_next]
      cases hhead : tail[0]? with
      | none => exact hp
      | some f =>
        have hkey' : 2 * p < f.1 := hal f (List.mem_of_getElem? hhead)
        dsimp only
        omega
  refine ⟨q, o, hq_mono_fin, hq_zero, hq_last, ?_⟩
  intro i
  let R := CakeLifo.retained b a A i
  have hR : R.card = a i := CakeLifo.retained_card b (q := a) A hA i
  let f_pos (r : Fin N) : Fin L := ⟨b.pos i r, b.bound i r⟩
  have hf_inj : Function.Injective f_pos := fun r s hrs => b.inj i (congrArg Fin.val hrs)
  let slots : Finset (Fin (2 * n - 2 + 1)) := Finset.univ.filter fun j => o j = i
  let piece (j : Fin (2 * n - 2 + 1)) : Finset (Fin L) :=
    Finset.univ.filter fun h : Fin L => (q j.castSucc).val ≤ h.val ∧ h.val < (q j.succ).val ∧ w h = i
  have hsub : R.image f_pos ⊆ slots.biUnion piece := by
    intro h hh
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hh
    have hs : CakeLifo.served a (w' (b.pos i r)) (b.pos i r)
        (CakeLifo.stateAt a w' arr (b.pos i r)) :=
      (Finset.mem_filter.mp hr).2
    obtain ⟨j, hoj, hlo, hhi⟩ := hcover_served (b.pos i r) (b.bound i r) hs
    have hcol' : w' (b.pos i r) = i := b.color i r
    have hcol : w (f_pos r) = i := by
      have hw' : w' (b.pos i r) = w (f_pos r) := by
        dsimp only [w', f_pos]
        rw [dif_pos (b.bound i r)]
      exact hw'.symm.trans hcol'
    refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoj.trans hcol'⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi, hcol⟩
  have hpiece (j : Fin (2 * n - 2 + 1)) : (piece j).card = cnt i (q j.succ) - cnt i (q j.castSucc) := by
    let A_j : Finset (Fin L) := Finset.univ.filter fun h : Fin L => h.val < (q j.castSucc).val ∧ w h = i
    let B_j : Finset (Fin L) := Finset.univ.filter fun h : Fin L => h.val < (q j.succ).val ∧ w h = i
    have hle : (q j.castSucc).val ≤ (q j.succ).val := hq_mono_fin (Fin.castSucc_le_succ j)
    have hAB : A_j ⊆ B_j := by
      intro h hh
      simp only [A_j, B_j, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact ⟨lt_of_lt_of_le hh.1 hle, hh.2⟩
    have hdiff : piece j = B_j \ A_j := by
      ext h
      simp only [piece, A_j, B_j, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hwi : w h = i
      · simp only [hwi, and_true, true_and]
        omega
      · simp [hwi]
    rw [hdiff, Finset.card_sdiff_of_subset hAB]
  calc
    a i = R.card := hR.symm
    _ = (R.image f_pos).card := (Finset.card_image_of_injective R hf_inj).symm
    _ ≤ (slots.biUnion piece).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ slots, (piece j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ slots, (cnt i (q j.succ) - cnt i (q j.castSucc)) :=
      Finset.sum_congr rfl fun j _ => hpiece j
    _ = ∑ j, if o j = i then cnt i (q j.succ) - cnt i (q j.castSucc) else 0 := by
      dsimp only [slots]
      rw [Finset.sum_filter]
