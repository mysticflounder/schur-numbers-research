/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.OddTest

namespace OddAudit

def unpack (n : ℕ) (b : List ℕ) (v : ℕ) : Bool :=
  bad n b (v >>> 16) (v % 4096) ((v >>> 12) % 16)

inductive Data where
  | row (values : List ℕ)
  | node (children : List Data)

def Data.get (t : Data) (i : ℕ) : Data :=
  match t with
  | .row _ => .row []
  | .node ts => ts[i]?.getD (.row [])

def Data.val (t : Data) (i : ℕ) : ℕ :=
  match t with
  | .row vs => vs[i]?.getD 0
  | .node _ => 0

def small (live : List (List ℕ)) (b : List ℕ) (v : ℕ) : Bool :=
  if v = 0 then live.contains b
  else if v ≤ 12 then decide (cost v b < cost 1 b)
  else unpack 13 b v

def sweep (live : List (List ℕ)) (r hi : ℕ) (acc : List ℕ) (t : Data) : Bool :=
  match r with
  | 0 => (List.range hi).all fun x => small live (x :: acc) (t.val x)
  | d+1 => (List.range hi).all fun x => sweep live d (x+1) (x :: acc) (t.get x)

def above (acc : List ℕ) (bs : List ℕ) (t : Data) : Bool :=
  match bs with
  | [] => false
  | [x] => (List.range 3).all fun i => unpack 39 ((x+13*i) :: acc) (t.val i)
  | x :: y :: ys => (List.range 3).all fun i => above ((x+13*i) :: acc) (y :: ys) (t.get i)

end OddAudit
