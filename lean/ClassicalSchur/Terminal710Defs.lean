/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
/-! Parity cells for the size 26, fourteen-high terminal certificate. -/
namespace ClassicalSchur.Terminal710

structure Cell where
  a : Nat
  b : Nat
  n : Nat

def cell (a b n : Nat) : List Cell := cond (Nat.beq n 0) [] [⟨a,b,n⟩]
def width (c : Cell) : Nat := Nat.succ (Nat.div (Nat.sub c.b c.a) 2)
def half (c : Cell) : Nat := Nat.div (width c) 2
def child (pre suf : List Cell) (c : Cell) (k : Nat) : List Cell :=
  pre ++ suf ++ cell c.a (Nat.sub (Nat.add c.a (Nat.mul 2 (half c))) 2) k ++
    cell (Nat.add c.a (Nat.mul 2 (half c))) c.b (Nat.sub c.n k)
def leftMin (c : Cell) : Nat := Nat.sub c.n (Nat.sub (width c) (half c))
def children (pre suf : List Cell) (c : Cell) : List (List Cell) :=
  (List.range (Nat.sub (Nat.succ (Nat.min c.n (half c))) (leftMin c))).map fun j =>
    child pre suf c (Nat.add (leftMin c) j)
def root : List Cell := [⟨1,271,7⟩,⟨2,272,4⟩,⟨275,545,10⟩,⟨274,544,4⟩]

def hit (m l r : Nat) : Nat :=
  cond (Nat.beq (Nat.mod (Nat.shiftRight m l) (Nat.pow 2 (Nat.sub (Nat.succ r) l))) 0) 0 1
def sing (p m : Nat) (c : Cell) : Nat :=
  Nat.add (cond (Nat.beq (Nat.mod c.a 2) p)
    (Nat.add (hit m c.a c.b) (hit m (Nat.sub 546 c.b) (Nat.sub 546 c.a))) 0)
    (cond (Nat.beq (Nat.mod c.a 2) 0) (hit m (Nat.div c.a 2) (Nat.div c.b 2)) 0)
def plus (p m : Nat) (c d : Cell) : Nat :=
  cond (Nat.beq (Nat.mod (Nat.add c.a d.a) 2) p)
    (hit m (Nat.add c.a d.a) (Nat.add c.b d.b)) 0
def gap (p m : Nat) (c d : Cell) : Nat :=
  cond (Nat.beq (Nat.mod (Nat.add c.a d.a) 2) p)
    (hit m (Nat.max (Nat.sub c.a d.b) (Nat.sub d.a c.b))
      (Nat.max (Nat.sub c.b d.a) (Nat.sub d.b c.a))) 0
def within (p m : Nat) (c : Cell) : Nat :=
  Nat.add (Nat.mul c.n (sing p m c))
    (Nat.add (Nat.mul (Nat.div (Nat.mul c.n (Nat.succ c.n)) 2) (plus p m c c))
     (Nat.mul (Nat.div (Nat.mul c.n (Nat.sub c.n 1)) 2) (gap p m c c)))
noncomputable def row (p m : Nat) (c : Cell) (S : List Cell) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun d _ t =>
    Nat.add (Nat.mul d.n (Nat.add (plus p m c d) (gap p m c d))) t) S
noncomputable def capacity (p m : Nat) (S : List Cell) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun c s t =>
    Nat.add (within p m c) (Nat.add (Nat.mul c.n (row p m c s)) t)) S
def price (p m x : Nat) : Nat :=
  cond (Nat.beq (Nat.mod x 2) p) (Nat.mod (Nat.shiftRight m x) 2) 0

end ClassicalSchur.Terminal710
