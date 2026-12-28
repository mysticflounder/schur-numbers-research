/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90Second
import ClassicalSchur.Rule90Near
import ClassicalSchur.Rule90Joint
import ClassicalSchur.LocalCountingBlockers

/-! Fixed-label distance bounds for the two near-colourings of the
375-site Rule 90 intersection. Each row below is a set of disjoint old
site pairs. A repeated entry is a singleton blocker. The rows are ordered
by reference word, insertion site 8 or 16, and old colour 0 through 4.
The kernel checks every blocker and every disjointness condition.
The descending scan in research/rule90-546/joint.py found the rows. -/

namespace ClassicalSchur.Rule90.MinedDistance

def rows : List (List (ℕ × ℕ)) := [
  [(540,532), (517,509), (470,462), (436,428), (420,412), (413,405), (316,308), (265,257), (249,241), (207,199), (191,183), (176,168), (160,152), (145,137), (134,126), (129,121), (103,95), (56,48), (40,32), (22,14)],
  [(542,534), (526,518), (510,502), (508,500), (494,486), (492,484), (485,477), (476,468), (469,461), (460,452), (453,445), (437,429), (225,217), (209,201), (193,185), (177,169), (175,167), (159,151), (143,135), (136,128), (127,119), (120,112), (104,96), (102,94), (88,80), (86,78), (70,62), (61,53), (54,46), (37,29), (21,13)],
  [],
  [(541,533), (519,511), (396,388), (380,372), (376,368), (364,356), (360,352), (348,340), (344,336), (332,324), (328,320), (312,304), (296,288), (292,284), (280,272), (276,268), (264,256), (260,252), (248,240), (244,236), (232,224), (228,220), (216,208), (200,192), (158,150), (113,105), (97,89), (81,73), (71,63), (65,57), (55,47), (49,41), (39,31), (33,25), (23,15), (17,9), (7,1)],
  [(544,536), (528,520), (512,504), (503,495), (496,488), (487,479), (480,472), (471,463), (464,456), (455,447), (448,440), (439,431), (438,430), (432,424), (423,415), (422,414), (416,408), (407,399), (406,398), (391,383), (390,382), (381,373), (375,367), (374,366), (365,357), (359,351), (358,350), (349,341), (343,335), (342,334), (333,325), (327,319), (326,318), (317,309), (311,303), (310,302), (301,293), (295,287), (294,286), (285,277), (279,271), (278,270), (269,261), (263,255), (262,254), (253,245), (247,239), (246,238), (237,229), (231,223), (230,222), (221,213), (214,206), (205,197), (198,190), (196,188), (189,181), (182,174), (180,172), (173,165), (164,156), (157,149), (148,140), (141,133), (132,124), (125,117), (116,108), (109,101), (100,92), (93,85), (84,76), (77,69), (68,60), (52,44), (36,28), (20,12), (4,4)],
  [(540,524), (509,493), (470,454), (436,420), (428,412), (413,397), (265,249), (257,241), (207,191), (199,183), (176,160), (168,152), (145,129), (137,121), (134,118), (103,87), (56,40), (48,32), (22,6)],
  [(542,526), (534,518), (510,494), (508,492), (502,486), (500,484), (485,469), (477,461), (476,460), (468,452), (453,437), (445,429), (225,209), (217,201), (193,177), (185,169), (175,159), (167,151), (143,127), (136,120), (135,119), (128,112), (104,88), (102,86), (96,80), (94,78), (70,54), (62,46), (53,37), (29,13), (21,5)],
  [],
  [(541,525), (535,519), (396,380), (388,372), (376,360), (368,352), (364,348), (356,340), (344,328), (336,320), (312,296), (304,288), (292,276), (284,268), (280,264), (272,256), (260,244), (252,236), (248,232), (240,224), (228,212), (216,200), (208,192), (113,97), (105,89), (81,65), (73,57), (71,55), (63,47), (49,33), (41,25), (39,23), (31,15), (17,1), (9,7)],
  [(544,528), (543,527), (536,520), (512,496), (504,488), (503,487), (495,479), (480,464), (472,456), (471,455), (463,447), (448,432), (440,424), (439,423), (438,422), (431,415), (430,414), (416,400), (407,391), (406,390), (399,383), (398,382), (381,365), (375,359), (374,358), (373,357), (367,351), (366,350), (349,333), (343,327), (342,326), (341,325), (335,319), (334,318), (317,301), (311,295), (310,294), (309,293), (303,287), (302,286), (285,269), (279,263), (278,262), (277,261), (271,255), (270,254), (253,237), (247,231), (246,230), (245,229), (239,223), (238,222), (221,205), (214,198), (213,197), (206,190), (196,180), (189,173), (188,172), (182,166), (181,165), (164,148), (157,141), (156,140), (149,133), (132,116), (125,109), (124,108), (117,101), (100,84), (93,77), (92,76), (85,69), (68,52), (60,44), (36,20), (28,12)],
  [(544,536), (488,480), (464,456), (455,447), (432,424), (423,415), (416,408), (399,391), (383,375), (381,373), (367,359), (351,343), (349,341), (317,309), (311,303), (295,287), (285,277), (279,271), (263,255), (261,253), (247,239), (231,223), (229,221), (222,214), (197,189), (190,182), (174,166), (172,164), (157,149), (156,148), (132,124), (100,92), (68,60), (52,44), (36,28), (20,12), (4,4)],
  [(540,532), (525,517), (524,516), (509,501), (504,496), (470,462), (439,431), (436,428), (420,412), (413,405), (397,389), (327,319), (324,316), (265,257), (249,241), (246,238), (215,207), (212,204), (199,191), (181,173), (176,168), (160,152), (153,145), (150,142), (137,129), (134,126), (95,87), (56,48), (40,32), (30,22)],
  [(541,533), (446,438), (430,422), (414,406), (404,396), (390,382), (388,380), (376,368), (372,364), (360,352), (356,348), (344,336), (340,332), (328,320), (312,304), (308,300), (296,288), (294,286), (292,284), (280,272), (276,268), (264,256), (260,252), (248,240), (244,236), (232,224), (228,220), (216,208), (200,192), (141,133), (117,109), (113,105), (97,89), (81,73), (71,63), (65,57), (55,47), (49,41), (39,31), (23,15), (9,1)],
  [(542,534), (535,527), (526,518), (508,500), (495,487), (494,486), (492,484), (485,477), (479,471), (476,468), (469,461), (453,445), (437,429), (233,225), (217,209), (201,193), (185,177), (175,167), (159,151), (143,135), (136,128), (127,119), (120,112), (110,102), (104,96), (94,86), (88,80), (78,70), (62,54)],
  [],
  [(480,464), (448,432), (424,408), (416,400), (415,399), (391,375), (383,367), (381,365), (374,358), (359,343), (351,335), (349,333), (334,318), (317,301), (311,295), (303,287), (279,263), (277,261), (271,255), (270,254), (247,231), (245,229), (239,223), (222,206), (213,197), (190,174), (188,172), (182,166), (164,148), (132,116), (100,84), (68,52), (60,44), (36,20), (28,12)],
  [(540,524), (532,516), (525,509), (517,501), (470,454), (436,420), (428,412), (413,397), (405,389), (265,249), (257,241), (246,230), (215,199), (212,196), (207,191), (181,165), (176,160), (168,152), (153,137), (150,134), (145,129), (142,126), (95,79), (56,40), (48,32), (33,17), (30,14)],
  [(446,430), (438,422), (406,390), (404,388), (396,380), (382,366), (376,360), (372,356), (368,352), (364,348), (344,328), (342,326), (336,320), (312,296), (310,294), (308,292), (304,288), (300,284), (280,264), (278,262), (276,260), (272,256), (268,252), (248,232), (244,228), (240,224), (236,220), (216,200), (208,192), (133,117), (113,97), (109,93), (105,89), (81,65), (73,57), (71,55), (63,47), (41,25), (39,23), (37,21), (31,15), (9,7)],
  [(542,526), (534,518), (527,511), (510,494), (508,492), (500,484), (495,479), (487,471), (485,469), (477,461), (476,460), (453,437), (445,429), (233,217), (225,209), (201,185), (193,177), (175,159), (167,151), (143,127), (136,120), (135,119), (128,112), (110,94), (104,88), (102,86), (96,80), (78,62), (70,54), (69,53)],
  []
]


def source (b : Bool) : ℕ → Fin 5 := if b then second else near
def site (h : Fin 2) : ℕ := if h = 0 then 8 else 16
def row (b : Bool) (h : Fin 2) (c : Fin 5) : List (ℕ × ℕ) :=
  rows[((if b then 10 else 0) + h.val * 5 + c.val)]!
def oldClass (b : Bool) (c : Fin 5) : Finset ℕ :=
  Joint.E.filter (fun x => source b x = c)

local instance (x a b : ℕ) : Decidable (InsertionBlocker x a b) := by
  unfold InsertionBlocker
  infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem packed (b : Bool) (h : Fin 2) (c : Fin 5) :
    Nonempty (InsertionPacking (oldClass b c) (site h) (row b h c).length) := by
  let L := row b h c
  refine ⟨⟨fun t => (L.get t).1, fun t => (L.get t).2, ?_, ?_, ?_, ?_⟩⟩
  · change ∀ t : Fin L.length, (L.get t).1 ∈ oldClass b c
    cases b <;> fin_cases h <;> fin_cases c <;> decide +kernel
  · change ∀ t : Fin L.length, (L.get t).2 ∈ oldClass b c
    cases b <;> fin_cases h <;> fin_cases c <;> decide +kernel
  · change ∀ t : Fin L.length, InsertionBlocker (site h) (L.get t).1 (L.get t).2
    cases b <;> fin_cases h <;> fin_cases c <;> decide +kernel
  · change ∀ s t : Fin L.length, s ≠ t →
      (L.get s).1 ≠ (L.get t).1 ∧ (L.get s).1 ≠ (L.get t).2 ∧
      (L.get s).2 ≠ (L.get t).1 ∧ (L.get s).2 ≠ (L.get t).2
    cases b <;> fin_cases h <;> fin_cases c <;> decide +kernel

private theorem paired {w v : ℕ → Fin 5} {m n : ℕ}
    (hc : Proper D v) (h8 : v 8 ≠ w 8) (h16 : v 16 ≠ w 16)
    (p : InsertionPacking (Joint.E.filter fun x => w x = v 8) 8 m)
    (q : InsertionPacking (Joint.E.filter fun x => w x = v 16) 16 n) :
    m+n+2 ≤ (D.filter fun x => v x ≠ w x).card := by
  classical
  have hd8 : 8 ∈ D := (mem_D 8).2 (by decide)
  have hd16 : 16 ∈ D := (mem_D 16).2 (by decide)
  have hne : v 8 ≠ v 16 := fun e => hc 8 hd8 8 hd8 hd16 rfl e
  let B (a : Fin 5) := D.filter fun x => v x = a
  have hfree (a : Fin 5) : SumFree ((B a : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hxy' := Finset.mem_filter.mp hxy
    exact hc x hx'.1 y hy'.1 hxy'.1 (hx'.2.trans hy'.2.symm) (hx'.2.trans hxy'.2.symm)
  let P := (Joint.E.filter fun x => w x = v 8) \ B (v 8)
  let Q := (Joint.E.filter fun x => w x = v 16) \ B (v 16)
  have hp : m ≤ P.card := p.card_le_sdiff (hfree _) (by simp [B,hd8])
  have hq : n ≤ Q.card := q.card_le_sdiff (hfree _) (by simp [B,hd16])
  have dis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have a := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
    have b := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
    exact hne (a.symm.trans b)
  have he8 : 8 ∉ P ∪ Q := by
    simp only [P,Q,Finset.mem_union,Finset.mem_sdiff,Finset.mem_filter,not_or]
    constructor <;> intro h <;> exact (Joint.mem_E.mp h.1.1).2.1 rfl
  have he16 : 16 ∉ P ∪ Q := by
    simp only [P,Q,Finset.mem_union,Finset.mem_sdiff,Finset.mem_filter,not_or]
    constructor <;> intro h <;> exact (Joint.mem_E.mp h.1.1).1 rfl
  have sub : insert 8 (insert 16 (P ∪ Q)) ⊆ D.filter (fun x => v x ≠ w x) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_union] at hx
    rcases hx with rfl | rfl | hx | hx
    · exact Finset.mem_filter.mpr ⟨hd8,h8⟩
    · exact Finset.mem_filter.mpr ⟨hd16,h16⟩
    · have hx' := Finset.mem_sdiff.mp hx
      have a := Finset.mem_filter.mp hx'.1
      refine Finset.mem_filter.mpr ⟨(Joint.mem_E.mp a.1).2.2, ?_⟩
      intro e
      exact hx'.2 (Finset.mem_filter.mpr ⟨(Joint.mem_E.mp a.1).2.2,e.trans a.2⟩)
    · have hx' := Finset.mem_sdiff.mp hx
      have a := Finset.mem_filter.mp hx'.1
      refine Finset.mem_filter.mpr ⟨(Joint.mem_E.mp a.1).2.2, ?_⟩
      intro e
      exact hx'.2 (Finset.mem_filter.mpr ⟨(Joint.mem_E.mp a.1).2.2,e.trans a.2⟩)
  have hn : 8 ∉ insert 16 (P ∪ Q) := by simp [he8]
  have hcard := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem he16,
    Finset.card_union_of_disjoint dis] at hcard
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem lengths_first :
    ∀ a b : Fin 5, a ≠ b → a ≠ 2 → b ≠ 2 →
      50 ≤ (row false 0 a).length + (row false 1 b).length := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem lengths_second :
    ∀ a b : Fin 5, a ≠ b → a ≠ 4 → b ≠ 4 →
      56 ≤ (row true 0 a).length + (row true 1 b).length := by decide +kernel

/-- If both distinguished sites change from their first-word colours,
at least 52 sites change. Colours here are fixed, not renamed. -/
theorem first_both_changed {v : ℕ → Fin 5} (hc : Proper D v)
    (h8 : v 8 ≠ near 8) (h16 : v 16 ≠ near 16) :
    52 ≤ (D.filter fun x => v x ≠ near x).card := by
  have c8 : near 8 = 2 := by decide +kernel
  have c16 : near 16 = 2 := by decide +kernel
  have hne : v 8 ≠ v 16 := fun e =>
    hc 8 ((mem_D 8).2 (by decide)) 8 ((mem_D 8).2 (by decide))
      ((mem_D 16).2 (by decide)) rfl e
  obtain ⟨p⟩ := packed false 0 (v 8)
  obtain ⟨q⟩ := packed false 1 (v 16)
  have hp : InsertionPacking (Joint.E.filter fun x => near x = v 8) 8
      (row false 0 (v 8)).length := by simpa [oldClass,source,site] using p
  have hq : InsertionPacking (Joint.E.filter fun x => near x = v 16) 16
      (row false 1 (v 16)).length := by simpa [oldClass,source,site] using q
  have low := paired hc h8 h16 hp hq
  have sizes := lengths_first (v 8) (v 16) hne (by simpa [c8] using h8) (by simpa [c16] using h16)
  omega

/-- If both distinguished sites change from their second-word colours,
at least 58 sites change. Colours here are fixed, not renamed. -/
theorem second_both_changed {v : ℕ → Fin 5} (hc : Proper D v)
    (h8 : v 8 ≠ second 8) (h16 : v 16 ≠ second 16) :
    58 ≤ (D.filter fun x => v x ≠ second x).card := by
  have c8 : second 8 = 4 := by decide +kernel
  have c16 : second 16 = 4 := by decide +kernel
  have hne : v 8 ≠ v 16 := fun e =>
    hc 8 ((mem_D 8).2 (by decide)) 8 ((mem_D 8).2 (by decide))
      ((mem_D 16).2 (by decide)) rfl e
  obtain ⟨p⟩ := packed true 0 (v 8)
  obtain ⟨q⟩ := packed true 1 (v 16)
  have hp : InsertionPacking (Joint.E.filter fun x => second x = v 8) 8
      (row true 0 (v 8)).length := by simpa [oldClass,source,site] using p
  have hq : InsertionPacking (Joint.E.filter fun x => second x = v 16) 16
      (row true 1 (v 16)).length := by simpa [oldClass,source,site] using q
  have low := paired hc h8 h16 hp hq
  have sizes := lengths_second (v 8) (v 16) hne (by simpa [c8] using h8) (by simpa [c16] using h16)
  omega

end ClassicalSchur.Rule90.MinedDistance
