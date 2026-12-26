/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import Std

namespace Upper26Finite

abbrev Grid := Array Int

def loss (z : Nat) : Int := Int.ofNat (303 - z)

def single (a y : Nat) : Int :=
  loss a + loss (546 - a) +
    if a % 2 = 1 then (303 : Int) - Int.ofNat y else loss (a / 2)

def infinity : Int := 1125899906842624

def step (p q y h x : Nat) (low high : Array Int) (previous : Grid) : Grid :=
  Array.ofFn fun index : Fin ((p + 1) * (q + 1)) => Id.run do
    let i := index.val / (q + 1)
    let j := index.val % (q + 1)
    let mut best := previous[index.val]!
    if i > 0 then
      let v := previous[(i-1) * (q+1) + j]!
      if v != infinity then
        best := min best (v + (Int.ofNat x) * low[i-1]! +
          (Int.ofNat h) * (single x y + Int.ofNat (j*303)))
    if j > 0 then
      let v := previous[i * (q+1) + (j-1)]!
      if v != infinity then
        best := min best (v + (Int.ofNat x) * high[j-1]! +
          (Int.ofNat h) * single (546-x) y)
    return best

def initial (p q : Nat) : Grid :=
  (Array.replicate ((p+1)*(q+1)) infinity).set! 0 0

def run (p q y h : Nat) (low high : Array Int) : Nat → Grid
  | 0 => initial p q
  | n+1 => step p q y h (n+1) low high (run p q y h low high n)

def minimum (p q y h : Nat) (constant : Int) (low high : Array Int) : Int :=
  constant + (run p q y h low high 272)[p*(q+1)+q]!

def low16 : Array Int := #[-1,-3,-4,-6,-8,-11,-14,-17,-20]
def high16 : Array Int := #[30,26,22,18,15,12,9,6,3,0,-3,-6,0,-2,-4,-6]

def low15 : Array Int := #[-238,-299,-546,-828,-1139,-1388,-1585,-1853,-2281,-2563]
def high15 : Array Int := #[3570,3060,2555,2048,1604,1308,1183,976,598,336,195,130,8,-217,-598]

set_option maxRecDepth 1000000
set_option maxHeartbeats 0


end Upper26Finite
