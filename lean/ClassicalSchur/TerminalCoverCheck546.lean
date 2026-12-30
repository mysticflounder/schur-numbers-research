/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalChecker546

/-!
# A checker for four distances

A state is a list of cells. The cell `8 * b + n` has `n` entries, all of them bits of the mask `b`.
A token names a mask of the table, and splits the state by the first cell with an entry outside
that mask, or names two known entries `u`, `v` and removes `u + v`, `|u - v|` and, for `u = v`,
the half of `u`. Soundness is in `TerminalCoverSound546`.
-/

namespace ClassicalSchur.TerminalCoverCheck546
open TerminalChecker546

noncomputable def kids (g : Nat) (L : List Nat) :
    (List Nat → List Nat) → List (List Nat) → List (List Nat) :=
  List.rec (motive := fun _ => (List Nat → List Nat) → List (List Nat) → List (List Nat))
    (fun _ rest => rest)
    (fun c t ih put rest =>
      force (Nat.div c 8) fun b => force (Nat.mod c 8) fun n =>
      force (Nat.land b g) fun i => force (Nat.xor b i) fun o =>
        cond (Nat.beq i 0) (put (Nat.add (Nat.mul 8 o) n :: t) :: rest) <|
        cond (Nat.beq o 0) (ih (fun s => put (Nat.add (Nat.mul 8 i) n :: s)) rest) <|
          ((List.range (Nat.sub n 1)).map fun j =>
            put (Nat.add (Nat.mul 8 i) (Nat.sub n (Nat.succ j)) ::
              Nat.add (Nat.mul 8 o) (Nat.succ j) :: t)) ++
          (put (Nat.add (Nat.mul 8 o) n :: t) ::
            ih (fun s => put (Nat.add (Nat.mul 8 i) n :: s)) rest)) L

/-- Is `u` the only possible value of some cell? -/
noncomputable def pinned (u : Nat) (L : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun c _ ih => cond (Nat.beq (Nat.div c 8) (Nat.pow 2 u)) true ih) L

/-- The distances below 272 that the entries `u` and `v` exclude. -/
def banned (u v : Nat) : Nat :=
  Nat.land (Nat.sub (Nat.pow 2 272) 2)
    (Nat.lor (Nat.lor (Nat.pow 2 (Nat.add u v)) (Nat.pow 2 (Nat.sub u v)))
      (Nat.lor (Nat.pow 2 (Nat.sub v u))
        (cond (Nat.beq u v) (cond (Nat.beq (Nat.mod u 2) 0) (Nat.pow 2 (Nat.div u 2)) 0) 0)))

noncomputable def drop (x : Nat) (L : List Nat) :
    (List Nat → List Nat) → List (List Nat) → List (List Nat) :=
  List.rec (motive := fun _ => (List Nat → List Nat) → List (List Nat) → List (List Nat))
    (fun put rest => put [] :: rest)
    (fun c _ ih put rest =>
      force (Nat.div c 8) fun b => force (Nat.xor b (Nat.land b x)) fun o =>
        cond (Nat.beq o 0) rest
          (ih (fun s => put (Nat.add (Nat.mul 8 o) (Nat.mod c 8) :: s)) rest)) L

noncomputable def step (T x : Nat) (L : List Nat) (rest : List (List Nat)) : List (List Nat) :=
  force (Nat.mod x 4096) fun i =>
    cond (Nat.beq i 4095)
      (force (Nat.div x 4096) fun y => force (Nat.mod y 512) fun v => force (Nat.div y 512) fun u =>
        cond (and (and (Nat.ble u 271) (Nat.ble v 271)) (and (pinned u L) (pinned v L)))
          (force (banned u v) fun z => drop z L (fun s => s) rest) (L :: rest))
      (force (lane T 273 i) fun g => kids g L (fun s => s) rest)

noncomputable def run (T fuel : Nat) : Nat → List (List Nat) → List (List Nat) :=
  Nat.rec (motive := fun _ => Nat → List (List Nat) → List (List Nat)) (fun _ st => st)
    (fun _ ih t st => List.rec (motive := fun _ => List (List Nat)) []
      (fun top rest _ => forceList top fun L => force (Nat.shiftRight t 32) fun t' =>
        ih t' (step T (Nat.mod t 4294967296) L rest)) st) fuel

def eqStates : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | a :: s, b :: t => and (eqList a b) (eqStates s t)
  | _, _ => false

/-- Running the tokens turns stack `s` into stack `t`. -/
noncomputable def shard (T fuel tokens : Nat) (s t : List (List Nat)) : Bool :=
  eqStates (run T fuel tokens s) t

/-- The distances `d < 272` with `w ≤ j d mod m ≤ m - w`, and 272. -/
noncomputable def arc (m j w : Nat) : Nat :=
  Nat.lor (Nat.pow 2 272) (Nat.rec (motive := fun _ => Nat) 0 (fun d ih =>
    force (Nat.mod (Nat.mul j d) m) fun r =>
      cond (and (Nat.ble w r) (Nat.ble (Nat.add r w) m)) (Nat.lor ih (Nat.pow 2 d)) ih) 272)

/-- The masks of the table from number `i` on are the arcs of the listed patterns
`m + 256 j + 65536 w`, and each has `w / m > 69 / F`. -/
noncomputable def arcs (F T : Nat) (L : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun c _ ih i =>
    force (Nat.mod c 256) fun m => force (Nat.mod (Nat.div c 256) 256) fun j =>
    force (Nat.div c 65536) fun w =>
      and (and (Nat.ble w m) (Nat.ble (Nat.succ (Nat.mul 69 m)) (Nat.mul w F)))
        (and (Nat.beq (lane T 273 i) (arc m j w)) (force (Nat.succ i) ih))) L

end ClassicalSchur.TerminalCoverCheck546
