/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90Deletions
import ClassicalSchur.SiteBitTest

/-! Seven pair deletions on the common domain D. The three rows of
`research/rule90-546/pinned.txt` give the masks below, with bit x for site x. -/

namespace ClassicalSchur.Rule90

/-- Each pair can be deleted while keeping all eight required sites. -/
def deletionPairs : Finset (ℕ × ℕ) :=
  {(32,48), (32,64), (32,128), (24,48), (24,96), (48,72), (48,96)}

theorem deletionPairs_card : deletionPairs.card = 7 := by decide

theorem deletionPairs_sites (p : ℕ × ℕ) (hp : p ∈ deletionPairs) :
    p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 < p.2 ∧ p.1 ∉ requiredSites ∧ p.2 ∉ requiredSites := by
  simp only [deletionPairs, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [mem_D, mem_D] <;> decide

private def pinnedMask1 : Fin 5 → ℕ :=
  ![0x40205020502010201020100000000000010001002100200020002000000000800280008100805080400200020002000281028100810081408140004000400241220100,
    0x2010000000000040000000002010000000004020000000010000000000208040000001000010000202001040000000810000000002004000000000810001000100014002,
    0x4000400040004000411041100110511051105111511111111111111110511041100110030003000300020002000200020202020202022282228022800280,
    0x502050205020102010201020102010201020100000000000000000000000000000000202020203000100810081408140814081408140814081408140814081408040a060,
    0x1818181818181818181c181c181c1a0c1a0c0a0c0a0c0a0c0a0c0a0c0e0c060a060e060a060a060a060b060b070b070307030703070303030303030301030103010101010]

private def pinnedMask2 : Fin 5 → ℕ :=
  ![0x1000100010201020402040204000000000102011201100110001000000008000900011029102110201020000408040804080008102010201020102010040804080408142,
    0x2040000000100000000020400000010000000000000000000100001000010280000000000010104082010000000001000000800000000000408201000100030020,
    0x600000000000000000100011001100110011001100110011101110111101110011001100110011000100010003000300420042004200c200c200820082028202800280,
    0x1808181c181c181c181c181c180c180e1c0e0c0e0c0e0e0e0e0e0e0e0e0e060e060e060e060e060e060e03070307030703030303030303030303030301030103010301010,
    0x6110601020106010201020102010201020000000000000000000000000000000000002000200820082008300820083008300c300c100c100c100c1006100610061006000]

private def pinnedMask3 : Fin 5 → ℕ :=
  ![0xc00030000030010030010030000030010030010030800030800010800000c10030830030830010830010c30000c30000c30000c30000c30000c30010c30000c30000c100,
    0x2040812020011020011020411020409020409000400110000110200110200010004092004080024081020081120081922001902041812040810040810060010060410220,
    0x100310000400020004000000001000100000000300000000010000000001000800000000200130000000000008000000000c0030000000001002003000001c00081000040,
    0x1000401011400011000011000011000011010001011001010001010001010001010001010000010002010002010002010002000082020082020080022082022002822082,
    0x18000c18080c0c080e0c080e0c08060c08060c08060e0c060e0c070e0c03060c03060c03060e03070e03070603070601030601030701030701030601010301010301010]

private def pairMasks (p : ℕ × ℕ) (c : Fin 5) : ℕ :=
  let m := if p.1 = 32 then
      if p.2 = 128 then pinnedMask2 c else pinnedMask1 c
    else pinnedMask3 c
  m &&& (m ^^^ ((1 <<< p.1) ||| (1 <<< p.2)))

private def pairWord (p : ℕ × ℕ) (x : ℕ) : Fin 5 :=
  if (pairMasks p 0).testBit x then 0 else
  if (pairMasks p 1).testBit x then 1 else
  if (pairMasks p 2).testBit x then 2 else
  if (pairMasks p 3).testBit x then 3 else 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pair_checks :
    ∀ p ∈ deletionPairs, pairWord p 8 = 0 ∧ pairWord p 16 = 1 ∧
      (∀ c : Fin 5, IndependentSites.sumFreeBits (pairMasks p c) 544 = true) ∧
      (∀ x : Fin 545, 1 ≤ x.val →
        (x.val % 8 = 0 ∨ 4 ≤ x.val % 8 ∨ (x.val % 8 = 1 ∧ x.val ≤ 280)) →
        x.val ≠ p.1 → x.val ≠ p.2 → (pairMasks p (pairWord p x.val)).testBit x.val = true) := by
  decide +kernel

/-- The colouring for each deletion keeps distinct colours at 8 and 16. -/
theorem pair_deletion_colourable (p : ℕ × ℕ) (hp : p ∈ deletionPairs) :
    ∃ c, Proper ((D.erase p.1).erase p.2) c ∧ c 8 = 0 ∧ c 16 = 1 := by
  obtain ⟨h8, h16, safe, covers⟩ := pair_checks p hp
  refine ⟨pairWord p, ?_, h8, h16⟩
  let L : ℕ → Finset (Fin 5) := fun x ↦ Finset.univ.filter (fun c ↦ (pairMasks p c).testBit x)
  have test := IndependentSites.bit_test (N := 544) L (pairMasks p)
    (fun _ _ _ hc => (Finset.mem_filter.mp hc).2) safe
  have allowed (x : ℕ) (hx : x ∈ (D.erase p.1).erase p.2) :
      1 ≤ x ∧ x ≤ 544 ∧ pairWord p x ∈ L x := by
    obtain ⟨h2, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨h1, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨lo, up, pattern⟩ := (mem_D x).mp hx
    exact ⟨lo, up, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, covers ⟨x, by omega⟩ lo pattern h1 h2⟩⟩
  intro x hx y hy hz hxy hxz
  obtain ⟨lx, _, ax⟩ := allowed x hx
  obtain ⟨ly, _, ay⟩ := allowed y hy
  obtain ⟨_, uz, az⟩ := allowed (x+y) hz
  exact test x y lx ly uz (pairWord p x) ax (hxy.symm ▸ ay) (hxz.symm ▸ az)

/-- Every subset without a proper five-colouring meets all seven pairs. -/
theorem deletionPairs_of_noFive {S : Finset ℕ} (hS : S ⊆ D)
    (hn : ¬ ∃ c, Proper S c) : ∀ p ∈ deletionPairs, p.1 ∈ S ∨ p.2 ∈ S := by
  intro p hp
  by_contra! h
  obtain ⟨c, hc, _, _⟩ := pair_deletion_colourable p hp
  have sub : S ⊆ (D.erase p.1).erase p.2 := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hS hx⟩⟩
    · exact fun e ↦ h.2 (e ▸ hx)
    · exact fun e ↦ h.1 (e ▸ hx)
  exact hn ⟨c, fun x hx y hy hz ↦ hc x (sub hx) y (sub hy) (sub hz)⟩

end ClassicalSchur.Rule90
