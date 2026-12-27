/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.MixedPairCore
import ClassicalSchur.SiteBitTest

/-! Concrete seven-colour base. Digits are zero-indexed colours. The packed
word is line 929 of research/all-545-words-2.txt with sites 327 and 364 changed
to digit colours 2 and 7 respectively (site 219 already has digit colour 2).
Original line SHA-256: d2123a1335d8872e66bcabb35b93c39600cfa6fc019cb6a937174ee1a92fae8b.
Each three-bit digit at offset 3*i is the colour of site i. -/

namespace ClassicalSchur.SevenSplitBase

private def packed : ℕ := 0x129221826248c6c38d342322b88a14d161414228a420a314c6118db31b06c84a909b6155536d86aa8bb4c4d18dd22364464a909a2141434584208ba2ca114dd11b0a275e919510264a528889094912c42da26b60a6dc959355264a6ca8a9091652142dba5b08a0d9adb31036504c88ab29b2135525d91b6886e929b30325244c80a891b2121445c91d6a20dc15b450b28aca081945310460a4c8897016e035b85350dacaaa996d355465a4c8899290dc2db85070d0e2081a2831046514d08a8e82e04d38c370a4a1218292240

def base (i : ℕ) : Fin 7 := ⟨((packed >>> (3*i)) % 8) % 7, Nat.mod_lt _ (by decide)⟩

private def masks : Fin 7 → ℕ := ![0x20500204408845288400800000000004200442284408800100100200400000008400880108000000100200400400088110a21100210000000000080108a51088110200502
    ,0x188c20008221084021084631084221084631084201000010c423188c2018c42308842108862118c02188c621184000040210846310842210846310842010842208002188c
    ,0x701c0280500a01402000100a0140a000100a0140280500a0340e010100200500200500200500200404038160280500a0140280400028140280400020140280500a01c070
    ,0x200d511000000108730000000104618800000100630a20000004618e20000000730670000000238c31000000228630040000008c3104000000067084000000445580200
    ,0x2108208021002108418c20080108210c21080100420c4308c01000180310c210000042184600c00040188611c210040084218420840080218c10842004200820842000
    ,0x205402804000200c5728c01000080500a81004000800000200450a8050080080500a85100200000080010040a8050080004018a751802000100a0150200000000
    ,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem mask_safe : ∀ c : Fin 7, IndependentSites.sumFreeBits (masks c) 545 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem mask_cover : ∀ i : Fin 545, (masks (base (i.val+1))).testBit (i.val+1) = true := by
  decide +kernel

theorem base_proper : MixedPairCore.Proper 545 base := by
  have test := IndependentSites.bit_test (N := 545) (fun i => ({base i} : Finset (Fin 7))) masks
    (by
      intro i hi c hc
      have hi' := Finset.mem_Icc.mp hi
      simp only [Finset.mem_singleton] at hc
      subst c
      have h := mask_cover ⟨i-1, by omega⟩
      simpa only [Fin.val_mk, show i-1+1 = i by omega] using h) mask_safe
  intro x y hx hy hxy h
  apply test x y (by omega) (by omega) hxy (base x) (by simp)
  · simp [h.1]
  · simp [← h.2, ← h.1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem split_check : ∀ i : Fin 273, 1 ≤ i.val →
    (base i.val ≠ base (546-i.val) ↔ i.val=182) := by
  decide +kernel

theorem base_split : ∀ x, 1≤x → x≤272 → (base x ≠ base (546-x) ↔ x=182) := by
  intro x hx hx'
  exact split_check ⟨x, by omega⟩ hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem new_check : ∀ i : Fin 546, 1 ≤ i.val →
    (base i.val = 6 ↔ i.val=364) := by
  decide +kernel

theorem base_new : ∀ x, 1≤x → x≤545 → (base x = 6 ↔ x=364) := by
  intro x hx hx'
  exact new_check ⟨x, by omega⟩ hx

end ClassicalSchur.SevenSplitBase
