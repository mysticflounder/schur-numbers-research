/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90Joint
import ClassicalSchur.Rule90Second
import ClassicalSchur.SiteBitTest

/-! Finite checks for the words in research/rule90-546. -/

namespace ClassicalSchur.Rule90.MinedFinite

open ClassicalSchur.Rule90.Joint

/-- The 373 digits of research/rule90-546/three8.txt, in increasing site order. -/
def threePacked : ℕ := 0x37200046940037200036cc0036600036c40037200036c40036210036c40036220036c40036220026cc0036620026dc0016e20026d80016c20026d80006c20026d80006da0026d80006da0026da0006da0026da0016da0026da0020d90026da0020d80016da00a2d80206da0020d80206da0028d80206da0028d90206db00285b0242db00a81b0210db01281b0240db01281b02409b01191b02409b01191b00429b01091b00449b01091b00449b01091b00445b01032300c41b01112301441b01112301441b00812301040b000

def three (x : ℕ) : Fin 5 :=
  ⟨((threePacked >>> (3*x)) % 8) % 5, Nat.mod_lt _ (by decide)⟩

def word (a : Fin 5) (x : ℕ) : Fin 5 :=
  if x = 8 then a else three x

private def masks : Fin 5 → ℕ :=
  ![0x1000100010201020402040204000000000102011201100110001000000008000900011029102110201020000408040804080008002010201020102010040804080408042,
    0x2040000000100000000020400100010000000000000000000100001000010280000000000010004082010000000001000100800000000000408201000100020020,
    0x600000000000000000100011001100110011001100110011101110111101110011001100110011000100010003000300420042004200c200c200820082028202800280,
    0x1808181c181c181c181c181c180c180e0c0e0c0e0c0e0e0e0e0e0e0e0e0e060e060e060e060e060e060f03070307030703030303030303030303030301030103010301010,
    0x6110601020106010201020102010201020000000000000000000000000000000000002000200820082008300820083008300c300c100c100c100c1006100610061006000]

private def mask (a c : Fin 5) : ℕ :=
  if a = c then masks c ||| (1 <<< 8) else masks c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checks :
    ∀ a ∈ ({0,1,4} : Finset (Fin 5)),
      (∀ c : Fin 5, IndependentSites.sumFreeBits (mask a c) 544 = true) ∧
      (∀ x : Fin 545, x.val ∈ insert 8 E →
        (mask a (word a x.val)).testBit x.val = true) := by
  decide +kernel

/-- Each of the three displayed insertions yields a proper colouring. -/
theorem proper_insert_eight (a : Fin 5) (ha : a ∈ ({0,1,4} : Finset (Fin 5))) :
    Proper (insert 8 E) (word a) := by
  obtain ⟨safe,covers⟩ := checks a ha
  let L := fun x => if x ∈ insert 8 E then ({word a x} : Finset (Fin 5)) else ∅
  have allowed (x : ℕ) (hx : x ∈ insert 8 E) : word a x ∈ L x := by
    simp only [L, hx, ↓reduceIte, Finset.mem_singleton]
  have test := IndependentSites.bit_test (N := 544) L (mask a) (by
    intro i hi c hc
    by_cases h : i ∈ insert 8 E
    · simp only [L, h, ↓reduceIte, Finset.mem_singleton] at hc
      subst c
      exact covers ⟨i,by have := (Finset.mem_Icc.mp hi).2; omega⟩ h
    · simp only [L, h, ↓reduceIte, Finset.notMem_empty] at hc) safe
  have bounds {i : ℕ} (hi : i ∈ insert 8 E) : 1 ≤ i ∧ i ≤ 544 := by
    rcases Finset.mem_insert.mp hi with rfl | hi
    · decide
    · exact ⟨((mem_D i).mp (mem_E.mp hi).2.2).1,
        ((mem_D i).mp (mem_E.mp hi).2.2).2.1⟩
  intro x hx y hy hz hxy hxz
  apply test x y (bounds hx).1 (bounds hy).1 (bounds hz).2 (word a x) (allowed x hx)
  · rw [hxy]
    exact allowed y hy
  · rw [hxz]
    exact allowed (x+y) hz

private theorem legal_of_proper {c : ℕ → Fin 5} {i : ℕ}
    (h : Proper (insert i E) c) : Available c i (c i) := by
  rintro (⟨hd,he⟩ | ⟨x,hx,y,hy,h1,h2,he | he⟩)
  · exact h i (Finset.mem_insert_self _ _) i (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem hd) rfl he.symm
  · subst i
    exact h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      (Finset.mem_insert_self _ _) (h1.trans h2.symm) h1
  · subst y
    exact h i (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx)
      (Finset.mem_insert_of_mem hy) h1.symm h2.symm

private theorem word_eq_on {a : Fin 5} {x : ℕ} (hx : x ∈ E) : word a x = three x := by
  have hn := (mem_E.mp hx).2.1
  simp [word,hn]

private theorem blocked_word {a b : Fin 5} {i : ℕ} :
    Blocked (word a) i b ↔ Blocked three i b := by
  unfold Blocked
  constructor <;> rintro (⟨hx,h⟩ | ⟨x,hx,y,hy,h1,h2,he⟩)
  · exact .inl ⟨hx,(word_eq_on hx).symm.trans h⟩
  · exact .inr ⟨x,hx,y,hy,(word_eq_on hx).symm.trans h1,(word_eq_on hy).symm.trans h2,he⟩
  · exact .inl ⟨hx,(word_eq_on hx).trans h⟩
  · exact .inr ⟨x,hx,y,hy,(word_eq_on hx).trans h1,(word_eq_on hy).trans h2,he⟩

/-- The colours 0, 1, and 4 are available at site 8. -/
theorem three_available_eight (a : Fin 5) (ha : a ∈ ({0,1,4} : Finset (Fin 5))) :
    Available three 8 a := by
  have h := legal_of_proper (proper_insert_eight a ha)
  simp only [word, ↓reduceIte] at h
  exact fun hb => h ((blocked_word).mpr hb)

/-- Every colour is blocked at site 16. -/
theorem three_blocked_sixteen (a : Fin 5) : Blocked three 16 a := by
  fin_cases a
  · right; refine ⟨1,?_,15,?_,?_,?_,.inl ?_⟩ <;> decide +kernel
  · left; constructor <;> decide +kernel
  · right; refine ⟨7,?_,9,?_,?_,?_,.inl ?_⟩ <;> decide +kernel
  · right; refine ⟨4,?_,12,?_,?_,?_,.inl ?_⟩ <;> decide +kernel
  · right; refine ⟨13,?_,29,?_,?_,?_,.inr ?_⟩ <;> decide +kernel

/-- The remaining colours are blocked at site 8. -/
theorem three_blocked_eight (a : Fin 5) (ha : a = 2 ∨ a = 3) :
    Blocked three 8 a := by
  rcases ha with rfl | rfl
  · right; refine ⟨25,?_,33,?_,?_,?_,.inr ?_⟩ <;> decide +kernel
  · right; refine ⟨4,?_,4,?_,?_,?_,.inl ?_⟩ <;> decide +kernel

/-- The stored 373-site colouring is proper. -/
theorem three_proper : Proper E three := by
  have h := proper_insert_eight 0 (by decide)
  intro x hx y hy hz hxy hxz
  apply h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    (Finset.mem_insert_of_mem hz)
  · simpa only [word_eq_on hx, word_eq_on hy] using hxy
  · simpa only [word_eq_on hx, word_eq_on hz] using hxz

/-- Exactly the colours 0, 1 and 4 can be placed at site 8. -/
theorem three_available_eight_exact (a : Fin 5) :
    Available three 8 a ↔ a ∈ ({0,1,4} : Finset (Fin 5)) := by
  constructor
  · intro h
    fin_cases a
    · decide
    · decide
    · exact False.elim (h (three_blocked_eight 2 (.inl rfl)))
    · exact False.elim (h (three_blocked_eight 3 (.inr rfl)))
    · decide
  · exact three_available_eight a

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The two recorded near-colourings differ on at least 101 sites under
every renaming of the five colours. -/
theorem near_distance_lower :
    ∀ σ : Equiv.Perm (Fin 5), 101 ≤ (D.filter fun x => near x ≠ σ (second x)).card := by
  decide +kernel

/-- A permutation attaining the minimum distance. -/
def matchRename : Equiv.Perm (Fin 5) where
  toFun := ![4,0,3,1,2]
  invFun := ![1,3,4,2,0]
  left_inv := by decide
  right_inv := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem near_distance_exact :
    (D.filter fun x => near x ≠ matchRename (second x)).card = 101 := by
  decide +kernel

end ClassicalSchur.Rule90.MinedFinite
