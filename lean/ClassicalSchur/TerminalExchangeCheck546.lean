/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalChecker546

/-!
# A checker for sets with few loose sites

A state has the cells of the set, the cells of its marked members and the number of
unmarked members above 273. A token closes the top state by one of two interval tests,
or splits a cell of either list. Soundness is in `TerminalExchangeSound546`.
-/

namespace ClassicalSchur.TerminalExchangeCheck546
open TerminalChecker546

/-- At most how many of `y - x` and `x + y` are in `[l,r]`, for `x < y` in two cells. -/
noncomputable def joint (l r a b a' b' : Nat) : Nat :=
  force (pairHit l r a b a' b') fun k =>
    cond (Nat.beq k 2)
      (cond (Nat.ble (Nat.max a' (Nat.add l a)) (Nat.min b' (Nat.sub r a))) 2 1) k

noncomputable def countRow (l r a b : Nat) (L : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun d _ ih =>
    Nat.add (Nat.mul (joint l r a b (lo (cid d)) (hi (cid d))) (cnt d)) ih) L

noncomputable def countSum (l r : Nat) (L : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun c t ih =>
    force (lo (cid c)) fun a => force (hi (cid c)) fun b => force (cnt c) fun m =>
      Nat.add (Nat.add (Nat.add (Nat.mul m (singleHit l r a b))
        (Nat.mul (tri m) (joint l r a b a b)))
        (Nat.mul m (countRow l r a b t))) ih) L

abbrev State := List Nat × List Nat × Nat

def left (a : Nat) : Nat := Nat.succ (Nat.div (Nat.mul 546 a) 32)
def right (b : Nat) : Nat := Nat.min 545 (Nat.div (Nat.mul 546 b) 32)

noncomputable def onceKill (a b : Nat) (L : List Nat) : Bool :=
  force (left a) fun l => force (right b) fun r =>
    Nat.ble (Nat.succ (countSum l r L)) (demand l r)

noncomputable def twiceKill (a b : Nat) (L M : List Nat) (v : Nat) : Bool :=
  force (left a) fun l => force (right b) fun r =>
    and (Nat.ble 274 l) (Nat.ble (Nat.succ (Nat.add (Nat.add (countSum l r L) (countSum l r M))
      (Nat.mul 2 v))) (Nat.mul 2 (Nat.sub (Nat.succ r) l)))

noncomputable def kids (g : Nat) (L : List Nat) (bad : List State) (put : List Nat → State)
    (rest : List State) : List State :=
  List.rec (motive := fun _ => List State) bad (fun c suf _ =>
    force (cid c) fun i => force (cnt c) fun m =>
      cond (Nat.ble i 31)
        (force (Nat.sub m (half i)) fun a =>
          ((List.range (Nat.sub (Nat.succ (Nat.min m (half i))) a)).map fun j =>
            put (child (L.take g) suf i m (Nat.add a j))) ++ rest) bad) (L.drop g)

noncomputable def step (x : Nat) (L M : List Nat) (v : Nat) (rest : List State) : List State :=
  force (Nat.mod x 4) fun op => force (Nat.div x 4) fun g =>
  cond (Nat.beq op 0)
    (cond (onceKill (Nat.mod g 64) (Nat.div g 64) L) rest ((L, M, v) :: rest)) <|
  cond (Nat.beq op 1)
    (cond (twiceKill (Nat.mod g 64) (Nat.div g 64) L M v) rest ((L, M, v) :: rest)) <|
  cond (Nat.beq op 2)
    (kids g L ((L, M, v) :: rest) (fun K => (K, M, v)) rest)
    (kids g M ((L, M, v) :: rest) (fun K => (L, K, v)) rest)

noncomputable def run (fuel : Nat) : Nat → List State → List State :=
  Nat.rec (motive := fun _ => Nat → List State → List State) (fun _ st => st)
    (fun _ ih t st => List.rec (motive := fun _ => List State) []
      (fun top rest _ => forceList top.1 fun L => forceList top.2.1 fun M =>
        force top.2.2 fun v => force (Nat.shiftRight t 24) fun t' =>
          ih t' (step (Nat.mod t 16777216) L M v rest)) st) fuel

def eqStates : List State → List State → Bool
  | [], [] => true
  | a :: s, b :: t =>
    and (and (eqList a.1 b.1) (and (eqList a.2.1 b.2.1) (Nat.beq a.2.2 b.2.2))) (eqStates s t)
  | _, _ => false

/-- Running the tokens turns stack `s` into stack `t`. -/
noncomputable def shard (fuel tokens : Nat) (s t : List State) : Bool :=
  eqStates (run fuel tokens s) t

/-- One state for each position of `m` members and `n` marked ones relative to 136 and 273,
if the count on `[274, 545]` allows it. -/
noncomputable def roots (m n : Nat) : List State :=
  (List.range (Nat.succ m)).flatMap fun q =>
  (List.range (Nat.succ (Nat.min q n))).flatMap fun h =>
  (List.range (Nat.succ (Nat.sub m q))).flatMap fun s =>
  (List.range (Nat.succ (Nat.min s (Nat.sub n h)))).flatMap fun b =>
    cond (Nat.ble (Nat.sub (Nat.sub n h) b) (Nat.sub (Nat.sub m q) s))
      (forceList (cell 4 s ++ (cell 5 (Nat.sub (Nat.sub m q) s) ++ (cell 3 q ++ []))) fun L =>
        forceList (cell 4 b ++ (cell 5 (Nat.sub (Nat.sub n h) b) ++ (cell 3 h ++ []))) fun M =>
          cond (twiceKill 16 32 L M (Nat.sub q h)) [] [(L, M, Nat.sub q h)]) []

end ClassicalSchur.TerminalExchangeCheck546
