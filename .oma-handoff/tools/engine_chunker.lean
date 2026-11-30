notation "ℕ" => Nat
namespace EngineTest
-- Section 1. Computable kernel functions.

def PRIM : ℕ := 307444891294245705
def C_NUM : ℕ := 11547661790142179312242
def C_DEN : ℕ := 23058430092136939520000

def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 v
  | Nat.succ f, b, e => Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) v

def cheapDead (c3 : Bool) (v : ℕ) : Bool :=
  or (and c3 (not (Nat.beq (Nat.mod v 3) 1)))
    (and (Nat.blt 47 v) (not (Nat.beq (Nat.gcd v PRIM) 1)))

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

def emitLeaf (N : ℕ) (c3 : Bool) (w pw : ℕ) (acc : List ℕ) : List ℕ :=
  let p := Nat.mul pw w
  cond (and (Nat.blt N p) (Nat.blt p (Nat.mul 2 N)))
    (let v := Nat.sub p 1
     cond (cheapDead c3 v) acc (v :: acc))
    acc

def genInc (N : ℕ) (c3 : Bool) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], w, pw, acc => emitLeaf N c3 w pw acc
  | e :: t, w, pw, acc =>
    let cw := Nat.mul e.1 w
    cond (Nat.ble cw N)
      (genInc N c3 t cw (stepP N cw e.2 pw) (genInc N c3 t w pw acc))
      (emitLeaf N c3 w pw acc)

def genZ (N : ℕ) (c3 : Bool) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) 625) 0)))
      (let w5 := Nat.mul 5 w
       genZ N c3 OQ S k w5 (stepP N w5 4 pw) (genInc N c3 OQ w pw acc))
      acc

def insertLe (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: t => cond (Nat.beq x y) (y :: t) (cond (Nat.ble x y) (x :: y :: t) (y :: insertLe x t))

def isort : List ℕ → List ℕ
  | [] => []
  | x :: t => insertLe x (isort t)

def isBad (v : ℕ) : Bool := Nat.beq v 5

def isClosed (y : ℕ) : Bool := Nat.beq y 313

def deadFast (fu : ℕ) (c3 : Bool) (F : List ℕ) (v : ℕ) : Bool :=
  or (and c3 (not (Nat.beq (Nat.mod v 3) 1)))
    (or (isBad v) (or (memB v F)
      (and (Nat.blt 3 v) (not (Nat.beq (powMod v fu 3 (Nat.sub v 1)) 1)))))

def firstLive (fu : ℕ) (c3 : Bool) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | v :: r => cond (deadFast fu c3 F v) (firstLive fu c3 F r) (some (v, r))

def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

def snocO (e : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [e]
  | a :: t => a :: snocO e t

def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ (snocO (y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) OQ)

def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) 625) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul 1250 Pi) (Nat.mul 626 S)

def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 5 (Nat.succ r)) S) 625) 0) r (ledgerGo S k (Nat.succ r))

def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 3 0

def nextMers (N : ℕ) : ℕ :=
  cond (Nat.ble N 3) 3
    (cond (Nat.ble N 7) 7
      (cond (Nat.ble N 31) 31
        (cond (Nat.ble N 127) 127
          (cond (Nat.ble N 8191) 8191
            (cond (Nat.ble N 131071) 131071
              (cond (Nat.ble N 524287) 524287
                (cond (Nat.ble N 2147483647) 2147483647
                  (cond (Nat.ble N 2305843009213693951) 2305843009213693951 N))))))))

def align3 (step q1 : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod q1 3) 2) q1
    (cond (Nat.beq (Nat.mod (Nat.add q1 step) 3) 2) (Nat.add q1 step)
      (Nat.add q1 (Nat.mul 2 step)))

def minChildFast (N c : ℕ) (c3 : Bool) : ℕ :=
  let s2 := Nat.mul 2 c
  let q0 := Nat.mul (Nat.div (Nat.add N s2) s2) s2
  cond c3 (Nat.sub (align3 s2 q0) 1) (Nat.sub q0 1)

def openRatioFast (N : ℕ) (c3 : Bool) : List (ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], num, den => (num, den)
  | e :: t, num, den =>
    let q := minChildFast N e.1 c3
    openRatioFast N c3 t (Nat.mul num (Nat.succ q)) (Nat.mul den (Nat.sub q 1))

def lowOkFast (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) (c3 : Bool) : Bool :=
  cond (Nat.ble 5 N)
    (let r := ledgerLeftA S
     let M := nextMers N
     let p := openRatioFast N c3 OQ 1 1
     Nat.blt
       (Nat.mul (Nat.mul C_NUM S) (Nat.mul p.1 (Nat.mul (Nat.pow (Nat.succ N) r) (Nat.succ M))))
       (Nat.mul (Nat.mul C_DEN Pi) (Nat.mul p.2 (Nat.mul (Nat.pow (Nat.sub N 1) r) (Nat.sub M 3)))))
    false

def advN (N : ℕ) : ℕ := Nat.sub (Nat.mul 2 N) 1
def advP (PN N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 PN) N') (Nat.mul 2 PN) PN
def advFu (fu N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 N') (Nat.pow 256 fu)) fu (Nat.succ fu)

def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

def eqBool : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

def isHole : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List (ℕ × ℕ)) →
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _, _, _, _ => false
  | h :: t, Pi, N, S, PN, fu, c3, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S) (and (Nat.beq h.2.2.2.1 PN)
        (and (Nat.beq h.2.2.2.2.1 fu) (and (eqBool h.2.2.2.2.2.1 c3)
          (and (eqL h.2.2.2.2.2.2.1 F) (eqP h.2.2.2.2.2.2.2 OQ))))))))
      (isHole t Pi N S PN fu c3 F OQ)


def missIn (N Pi : ℕ) : List ℕ → Bool
  | [] => false
  | q :: t => or (and (Nat.blt q N) (not (Nat.beq (Nat.mod Pi q) 0))) (missIn N Pi t)

def search (mustIn mustOut : List ℕ)
    (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List (ℕ × ℕ))) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, winN, lowN, PN, fu, c3, chkUp, F, OQ, S, Pi, l =>
    or (and chkUp (upOkA Pi S)) (or (lowOkFast OQ S Pi lowN c3)
      (match firstLive fu c3 F l with
      | none =>
        let N' := advN winN
        let PN' := advP PN N'
        let fu' := advFu fu N'
        let F' := keepGe N' F
        or (missIn N' Pi mustIn)
          (or (isHole holes Pi N' S PN' fu' c3 F' OQ)
            (search mustIn mustOut holes f N' N' PN' fu' c3 false F' OQ S Pi
              (isort (genZ N' c3 OQ S 4 1 (Nat.mul 2 PN') []))))
      | some (y, r) =>
        let low' := Nat.succ y
        let c3' := or c3 (Nat.beq (Nat.mod low' 3) 0)
        let c3e := or c3 (Nat.beq y 3)
        and (cond (memB y mustOut) true
              (search mustIn mustOut holes f winN low' PN fu c3' true F (consO y PN (keepO low' OQ))
                (Nat.mul low' S) (Nat.mul y Pi)
                (keepR y (Nat.gcd low' Pi) (Nat.mul low' S) r)))
            (cond (memB y mustIn) true
              (search mustIn mustOut holes f winN low' PN fu c3e false F OQ S Pi r))))

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- the same recursion as `search`, returning (result, number of calls) -/
def searchC (mustIn mustOut : List ℕ)
    (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List (ℕ × ℕ))) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool × ℕ
  | 0, _, _, _, _, _, _, _, _, _, _, _ => (false, 1)
  | Nat.succ f, winN, lowN, PN, fu, c3, chkUp, F, OQ, S, Pi, l =>
    if (chkUp && upOkA Pi S) || lowOkFast OQ S Pi lowN c3 then (true, 1) else
      match firstLive fu c3 F l with
      | none =>
        let N' := advN winN
        let PN' := advP PN N'
        let fu' := advFu fu N'
        let F' := keepGe N' F
        if missIn N' Pi mustIn || isHole holes Pi N' S PN' fu' c3 F' OQ then (true, 1) else
          let r := searchC mustIn mustOut holes f N' N' PN' fu' c3 false F' OQ S Pi
              (isort (genZ N' c3 OQ S 4 1 (Nat.mul 2 PN') []))
          (r.1, r.2 + 1)
      | some (y, r) =>
        let low' := Nat.succ y
        let c3' := or c3 (Nat.beq (Nat.mod low' 3) 0)
        let c3e := or c3 (Nat.beq y 3)
        let a := if memB y mustOut then (true, 0) else
              searchC mustIn mustOut holes f winN low' PN fu c3' true F (consO y PN (keepO low' OQ))
                (Nat.mul low' S) (Nat.mul y Pi)
                (keepR y (Nat.gcd low' Pi) (Nat.mul low' S) r)
        if !a.1 then (false, a.2 + 1) else
        let b := if memB y mustIn then (true, 0) else
              searchC mustIn mustOut holes f winN low' PN fu c3e false F OQ S Pi r
        (b.1, a.2 + b.2 + 1)

def X0 : List ℕ := [79, 157, 313]
def root (mi mo : List ℕ) (fuel : ℕ) : Bool × ℕ :=
  searchC mi mo [] fuel 3 3 2 1 false true X0 [] (succProd X0) X0.prod (isort (genZ 3 false [] (succProd X0) 4 1 (2 * 2) []))


structure St where
  Pi : ℕ
  N : ℕ
  S : ℕ
  PN : ℕ
  fu : ℕ
  c3 : Bool
  F : List ℕ
  OQ : List (ℕ × ℕ)
  X : List ℕ

def St.key (s : St) : ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List (ℕ × ℕ) :=
  (s.Pi, s.N, s.S, s.PN, s.fu, s.c3, s.F, s.OQ)

structure Chunk where
  st : St
  size : ℕ
  holes : List St

/-- Mirror of `search` (holes = []) that cuts subtrees of size ≥ T at window boundaries.
Returns (ok, size of the part kept in the caller's chunk, direct holes of the caller's chunk). -/
partial def explore (mi mo : List ℕ) (T : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ →
      StateM (Array Chunk) (Bool × ℕ × List St)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => pure (false, 1, [])
  | Nat.succ f, winN, lowN, PN, fu, c3, chkUp, F, OQ, S, Pi, X, l => do
    if (chkUp && upOkA Pi S) || lowOkFast OQ S Pi lowN c3 then return (true, 1, []) else
    match firstLive fu c3 F l with
    | none =>
      let N' := advN winN
      let PN' := advP PN N'
      let fu' := advFu fu N'
      let F' := keepGe N' F
      if missIn N' Pi mi then return (true, 1, []) else
      let (ok, sz, hs) ← explore mi mo T f N' N' PN' fu' c3 false F' OQ S Pi X
          (isort (genZ N' c3 OQ S 4 1 (Nat.mul 2 PN') []))
      if !ok then return (false, sz + 1, hs) else
      let st : St := ⟨Pi, N', S, PN', fu', c3, F', OQ, X⟩
      if sz ≥ T then
        let arr ← get
        if !(arr.any (fun c => c.st.key == st.key)) then
          set (arr.push ⟨st, sz, hs⟩)
        return (true, 1, [st])
      else return (true, sz + 1, hs)
    | some (y, r) => do
      let low' := Nat.succ y
      let c3' := or c3 (Nat.beq (Nat.mod low' 3) 0)
      let c3e := or c3 (Nat.beq y 3)
      let a ← if memB y mo then pure (true, 0, []) else
          explore mi mo T f winN low' PN fu c3' true F (consO y PN (keepO low' OQ))
            (Nat.mul low' S) (Nat.mul y Pi) (y :: X) (keepR y (Nat.gcd low' Pi) (Nat.mul low' S) r)
      if !a.1 then return (false, a.2.1 + 1, a.2.2) else
      let b ← if memB y mi then pure (true, 0, []) else
          explore mi mo T f winN low' PN fu c3e false F OQ S Pi X r
      return (b.1, a.2.1 + b.2.1 + 1, a.2.2 ++ b.2.2)


def plan (mi mo : List ℕ) (T : ℕ) : Bool × ℕ × List St × Array Chunk :=
  let ((ok, sz, hs), arr) := (explore mi mo T 400 3 3 2 1 false true X0 [] (succProd X0) X0.prod X0
      (isort (genZ 3 false [] (succProd X0) 4 1 (2 * 2) []))).run #[]
  (ok, sz, hs, arr)


def showL (l : List ℕ) : String := "[" ++ ", ".intercalate (l.map toString) ++ "]"
def showQ (l : List (ℕ × ℕ)) : String := "[" ++ ", ".intercalate (l.map (fun p => s!"({p.1}, {p.2})")) ++ "]"
def showB (b : Bool) : String := if b then "true" else "false"

def emit (mi mo : List ℕ) (T : ℕ) : IO Unit := do
  let (ok, _sz, rootHoles, arr) := plan mi mo T
  if !ok then IO.println "-- PLAN FAILED"; return
  let root : Chunk := ⟨⟨X0.prod, 3, succProd X0, 2, 1, false, X0, [], X0⟩, 0, rootHoles⟩
  let chunks := arr.push root
  let idx (s : St) : ℕ := (chunks.findIdx? (fun c => c.st.key == s.key)).getD 999999
  let tup (s : St) : String :=
    let j := idx s
    s!"(x_h2_{j}.prod, {s.N}, succProd x_h2_{j}, {s.PN}, {s.fu}, {showB s.c3}, {showL s.F}, q_h2_{j})"
  for h : k in [0:chunks.size] do
    let c := chunks[k]
    IO.println s!"private def x_h2_{k} : List ℕ := {showL c.st.X}\n"
    IO.println s!"private def q_h2_{k} : List (ℕ × ℕ) := {showQ c.st.OQ}\n"
  for h : k in [0:chunks.size] do
    let c := chunks[k]
    let s := c.st
    let isRoot := k + 1 == chunks.size
    let holes := "[" ++ ", ".intercalate (c.holes.map tup) ++ "]"
    IO.println s!"private theorem c_h2_{k} : search mustIn_h2 mustOut_h2 {holes}"
    IO.println s!"    400 {s.N} {s.N} {s.PN} {s.fu} {showB s.c3} {showB isRoot} {showL s.F} q_h2_{k} (succProd x_h2_{k}) x_h2_{k}.prod"
    IO.println s!"    (isort (genZ {s.N} {showB s.c3} q_h2_{k} (succProd x_h2_{k}) 4 1 (2 * {s.PN}) [])) = true := by\n  decide +kernel\n"
  -- the composition, children first (array order is post-order)
  IO.println "-- COMPOSITION"
  for h : k in [0:chunks.size] do
    let c := chunks[k]
    let s := c.st
    IO.println s!"  have d_{k} : ∀ X, Inv P X {s.N} {s.PN} {s.fu} {showB s.c3} {showL s.F} q_h2_{k} (succProd x_h2_{k}) x_h2_{k}.prod → False :="
    if c.holes.isEmpty then
      IO.println s!"    chunk_sound C mustIn_h2 mustOut_h2 hIn hOut _ (fun _ _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _ _ _ (by norm_num) c_h2_{k}"
    else
      IO.println "    chunk_sound C mustIn_h2 mustOut_h2 hIn hOut _ (fun Pi N S PN fu c3 F OQ hmem => by"
      IO.println "      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem"
      let pat := " | ".intercalate (c.holes.map (fun _ => "⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩"))
      IO.println s!"      rcases hmem with {pat}"
      for hs in c.holes do
        IO.println s!"      · exact d_{idx hs}"
      IO.println s!"      ) _ _ _ _ _ _ _ _ _ _ (by norm_num) c_h2_{k}"
  IO.println s!"  exact d_{chunks.size - 1}"

#eval emit [3, 7, 13, 19, 23, 31, 37, 73, 127] [11, 61] 8000
end EngineTest
