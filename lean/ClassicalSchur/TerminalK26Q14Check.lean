/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Terminal710Defs

/-! Kernel checker for an explicit tree of parity cuts. Tokens below 32
split a cell, all others prove a deficit with the indicated table row. -/
namespace ClassicalSchur.TerminalK26Q14
open ClassicalSchur.Terminal710

noncomputable def force {β : Type} (n : Nat) (k : Nat → β) : β :=
  Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k (Nat.succ m)) n

noncomputable def forceCells {β : Type} (s : List Cell) : (List Cell → β) → β :=
  List.rec (motive := fun _ => (List Cell → β) → β) (fun k => k [])
    (fun c _ ih k => force c.a fun a => force c.b fun b => force c.n fun n =>
      ih fun t => k (⟨a,b,n⟩ :: t)) s

def entry (db i : Nat) : Nat := Nat.mod (Nat.shiftRight db (Nat.mul 557 i)) (Nat.pow 2 557)
def parity (x : Nat) := Nat.mod x 2
def mask (x : Nat) := Nat.shiftRight x 11
def quota (x : Nat) := Nat.mod (Nat.div x 2) 1024
noncomputable def kill (x : Nat) (s : List Cell) : Bool :=
  force (parity x) fun p => force (mask x) fun m =>
    Nat.ble (Nat.succ (capacity p m s)) (quota x)

def maySplit (c : Cell) : Bool :=
  and (Nat.ble 1 c.n) (and (Nat.ble c.a c.b) (Nat.ble 2 (width c)))

def root : List Cell := [⟨1,271,10⟩,⟨2,272,1⟩,⟨275,545,6⟩,⟨274,544,8⟩]

abbrev Stack := List (List Cell)
noncomputable def step (db x : Nat) (s : List Cell) (rest : Stack) : Stack :=
  cond (Nat.ble 32 x)
    (cond (kill (entry db (Nat.sub x 32)) s) rest (s :: rest))
    (List.rec (motive := fun _ => Stack) (s :: rest) (fun c tail _ =>
      cond (maySplit c) (children (s.take x) tail c ++ rest) (s :: rest)) (s.drop x))

noncomputable def run (db fuel : Nat) : Nat → Stack → Stack :=
  Nat.rec (motive := fun _ => Nat → Stack → Stack) (fun _ st => st)
    (fun _ ih tokens st => List.rec (motive := fun _ => Stack) [] (fun top rest _ =>
      forceCells top fun s => force (Nat.shiftRight tokens 11) fun t =>
        ih t (step db (Nat.mod tokens 2048) s rest)) st) fuel

def eqCells : List Cell → List Cell → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.a b.a)
      (and (Nat.beq a.b b.b) (and (Nat.beq a.n b.n) (eqCells s t)))
  | _, _ => false

def eqStack : Stack → Stack → Bool
  | [], [] => true
  | a :: s, b :: t => and (eqCells a b) (eqStack s t)
  | _, _ => false

noncomputable def shard (db fuel tokens : Nat) (s t : Stack) : Bool :=
  eqStack (run db fuel tokens s) t

end ClassicalSchur.TerminalK26Q14
