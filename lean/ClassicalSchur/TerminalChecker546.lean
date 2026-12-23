/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalData546

/-!
# A refinement-tree checker for the size-25 terminal certificate

A state is an increasing list of cells with member counts and a lower bound
for the weight of repeated low sums. Tokens are read from one natural number.
Each token closes the top state, splits one of its cells or raises its
repeat bound. Recursors are written out, and values are forced to literals,
for the benefit of kernel evaluation. Soundness is in `TerminalSound546`.
-/

namespace ClassicalSchur.TerminalChecker546
open TerminalData546

/-- Evaluate `n` to a literal before continuing. -/
noncomputable def force {β : Type} (n : Nat) (k : Nat → β) : β :=
  Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k (Nat.succ m)) n

noncomputable def forceList {β : Type} (L : List Nat) : (List Nat → β) → β :=
  List.rec (motive := fun _ => (List Nat → β) → β) (fun k => k [])
    (fun a _ ih k => force a fun a => ih fun t => k (a :: t)) L

/-- Lane `i` of width `b` in a packed table. -/
def lane (t b i : Nat) : Nat := Nat.mod (Nat.shiftRight t (Nat.mul b i)) (Nat.pow 2 b)

/-- Cells are coded as `32 * id + members`. -/
def cid (c : Nat) : Nat := Nat.div c 32
def cnt (c : Nat) : Nat := Nat.mod c 32
def lo (i : Nat) : Nat := lane loTable 10 i
def hi (i : Nat) : Nat := lane hiTable 10 i
def tri (m : Nat) : Nat := Nat.div (Nat.mul m (Nat.sub m 1)) 2

noncomputable def priceSum (T : Nat) (L : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun c _ ih => Nat.add (lane T 32 c) ih) L

noncomputable def spillRow (i : Nat) (L : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun d _ ih =>
    Nat.add (Nat.mul (lane spillTable 24 (Nat.add (Nat.mul 64 i) (cid d))) (cnt d)) ih) L

noncomputable def spillSum (L : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun c t ih =>
    Nat.add (Nat.add
      (Nat.mul (lane spillTable 24 (Nat.mul 65 (cid c))) (tri (cnt c)))
      (Nat.mul (cnt c) (spillRow (cid c) t))) ih) L

/-- Does `[a,b]` meet `[l,r]`? -/
def hit (l r a b : Nat) : Nat := cond (Nat.ble a r) (cond (Nat.ble l b) 1 0) 0

def singleHit (l r a b : Nat) : Nat :=
  Nat.add (Nat.add (hit l r a b) (hit l r (Nat.sub 546 b) (Nat.sub 546 a)))
    (Nat.add (hit l r (Nat.mul 2 a) (Nat.mul 2 b))
      (hit l r (Nat.div (Nat.succ a) 2) (Nat.div b 2)))

def pairHit (l r a b a' b' : Nat) : Nat :=
  Nat.add (hit l r (Nat.sub a' b) (Nat.sub b' a)) (hit l r (Nat.add a a') (Nat.add b b'))

noncomputable def windowRow (l r a b : Nat) (L : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun d _ ih =>
    Nat.add (Nat.mul (pairHit l r a b (lo (cid d)) (hi (cid d))) (cnt d)) ih) L

noncomputable def windowSum (l r : Nat) (L : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun c t ih =>
    force (lo (cid c)) fun a => force (hi (cid c)) fun b => force (cnt c) fun m =>
      Nat.add (Nat.add (Nat.add (Nat.mul m (singleHit l r a b))
        (Nat.mul (tri m) (pairHit l r a b a b)))
        (Nat.mul m (windowRow l r a b t))) ih) L

/-- Sites of `[l,r]` other than 273. -/
def demand (l r : Nat) : Nat :=
  Nat.sub (Nat.sub (Nat.succ r) l) (cond (Nat.ble l 273) (cond (Nat.ble 273 r) 1 0) 0)

/-- Lower bounds of consecutive members of one cell. -/
def lows (a m : Nat) : List Nat := (List.range m).map fun j => a + j

def highs (b m : Nat) : List Nat := (List.range m).map fun j => b + 1 - m + j

def blockLows (S : List Nat) : List Nat := S.flatMap fun c => lows (lo (cid c)) (cnt c)

def blockHighs (S : List Nat) : List Nat := S.flatMap fun c => highs (hi (cid c)) (cnt c)

/-- Total of the largest possible differences at rank distance at most `r`,
where the list pairs the lower bound of rank `t` with the upper bound of
rank `m - 1 - t`. -/
noncomputable def gapSum (r m : Nat) (Z : List (Nat × Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun p _ ih t =>
    Nat.add (Nat.mul (Nat.sub p.2 p.1) (Nat.sub (Nat.min r (Nat.sub m (Nat.succ t))) t))
      (ih (Nat.succ t))) Z

def total (S : List Nat) : Nat := (S.map cnt).sum

/-- The arithmetic test for `s` repeated sums. -/
noncomputable def repeatTest (S : List Nat) (r s : Nat) : Bool :=
  force (total S) fun m =>
  force (Nat.sub (Nat.mul r m) (Nat.div (Nat.mul r (Nat.succ r)) 2)) fun close =>
  force (Nat.sub close (Nat.mul s (Nat.sub s 1))) fun d =>
    and (Nat.ble (Nat.succ r) m)
      (Nat.ble (Nat.succ (gapSum r m ((blockLows S).zip (blockHighs S).reverse) 0))
        (Nat.add (tri d) close))

/-- Bound for the scaled weight of any sum of two sites in cells `i` to `j`. -/
def blockWeight (i j : Nat) : Nat :=
  lane blockTable 24 (Nat.add (Nat.mul 16 (Nat.div (Nat.sub (lo i) 1) 17))
    (Nat.div (Nat.sub (hi j) 1) 17))

def cell (i m : Nat) : List Nat := cond (Nat.beq m 0) [] [Nat.add (Nat.mul 32 i) m]

abbrev State := List Nat × Nat

def half (i : Nat) : Nat := Nat.div (Nat.sub (Nat.succ (hi i)) (lo i)) 2

/-- Give the left half of cell `c` exactly `k` members. -/
def child (pre suf : List Nat) (i m k : Nat) : List Nat :=
  pre ++ (cell (Nat.mul 2 i) k ++ (cell (Nat.succ (Nat.mul 2 i)) (Nat.sub m k) ++ suf))

noncomputable def children (pre suf : List Nat) (i m ch : Nat) (rest : List State) : List State :=
  force (Nat.sub m (half i)) fun a =>
    ((List.range (Nat.sub (Nat.succ (Nat.min m (half i))) a)).map fun j =>
      (child pre suf i m (Nat.add a j), ch)) ++ rest

noncomputable def priceKill (T goal : Nat) (L : List Nat) (ch : Nat) : Bool :=
  Nat.ble (Nat.succ (priceSum T L)) (Nat.add (Nat.add goal (spillSum L)) ch)

noncomputable def windowKill (a b : Nat) (L : List Nat) : Bool :=
  force (Nat.succ (Nat.div (Nat.mul 546 a) 16)) fun l =>
  force (Nat.min 545 (Nat.div (Nat.mul 546 b) 16)) fun r =>
    Nat.ble (Nat.succ (windowSum l r L)) (demand l r)

/-- One token applied to the top state. A failed test returns the stack. -/
noncomputable def step (x : Nat) (L : List Nat) (ch : Nat) (rest : List State) : List State :=
  force (Nat.mod x 4) fun op => force (Nat.div x 4) fun g =>
  cond (Nat.beq op 0)
    (cond (cond (Nat.beq g 0) (priceKill priceTable0 goal0 L ch)
      (priceKill priceTable1 goal1 L ch)) rest ((L, ch) :: rest)) <|
  cond (Nat.beq op 1)
    (cond (windowKill (Nat.mod g 32) (Nat.div g 32) L) rest ((L, ch) :: rest)) <|
  cond (Nat.beq op 2)
    (List.rec (motive := fun _ => List State) ((L, ch) :: rest) (fun c suf _ =>
      force (cid c) fun i => force (cnt c) fun m =>
        cond (Nat.ble i 31) (children (L.take g) suf i m ch rest) ((L, ch) :: rest))
      (L.drop g)) <|
  forceList ((L.drop (Nat.mod g 32)).take (Nat.mod (Nat.div g 32) 32)) fun S =>
  force (Nat.mod (Nat.div g 1024) 32) fun r => force (Nat.div g 32768) fun s =>
    List.rec (motive := fun _ => List State) ((L, ch) :: rest) (fun c t _ =>
      force (cid c) fun i => force (cid (t.getLastD c)) fun j =>
        cond (and (Nat.ble (hi j) 272) (repeatTest S r s))
          (force (Nat.mul s (blockWeight i j)) fun ch' => (L, ch') :: rest)
          ((L, ch) :: rest)) S

noncomputable def run (fuel : Nat) : Nat → List State → List State :=
  Nat.rec (motive := fun _ => Nat → List State → List State) (fun _ st => st)
    (fun _ ih t st => List.rec (motive := fun _ => List State) []
      (fun top rest _ => forceList top.1 fun L => force top.2 fun ch =>
        force (Nat.shiftRight t 24) fun t' =>
          ih t' (step (Nat.mod t 16777216) L ch rest)) st) fuel

def eqList : List Nat → List Nat → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqList s t)
  | _, _ => false

def eqStack : List State → List State → Bool
  | [], [] => true
  | a :: s, b :: t => and (and (eqList a.1 b.1) (Nat.beq a.2 b.2)) (eqStack s t)
  | _, _ => false

/-- Running the tokens turns stack `s` into stack `t`. -/
noncomputable def shard (fuel tokens : Nat) (s t : List State) : Bool :=
  eqStack (run fuel tokens s) t

end ClassicalSchur.TerminalChecker546
