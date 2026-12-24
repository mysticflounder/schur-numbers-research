/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClassicalSchur.ModularRoutes545
import ClassicalSchur.UnitFeasibility545
import ClassicalSchur.ModularModel545Row04

/-!
# Attainment of every entry in the modular route table

For a singleton row the proper completion supplied by the unit feasibility
theorem suffices. For patterns 3 and 4 the five packed words below witness
the routes individually. As in the unit certificates, site i starts at bit 3i.
-/

namespace ClassicalSchur.Locked545.ModularRoutes
open ImageCheck

private theorem proper_completion {K : List Nat} (hK : K ∈ cores) :
    ∃ w, Completes K w ∧ SchurColoring 545 w := by
  classical
  have hpos : 0 < (feasibleUnits K true).length := by
    rw [(feasible_units_per_pattern hK).2]
    split <;> decide
  have hm := List.getElem_mem (l := feasibleUnits K true) (n := 0) hpos
  unfold feasibleUnits at hm
  obtain ⟨w, hc, _, hp⟩ := of_decide_eq_true (List.mem_filter.mp hm).2
  exact ⟨w, hc, hp rfl⟩

private def checkWitness (i : Nat) (r : Nat × Nat) (p : Nat) : Bool :=
  let w := readWord p
  checkFixed w 1 cores[i]! && checkProper w && candidates.contains r &&
    (legs r).all fun (a,b) => w a == w b && w a == w ((a + b) % 546)

private theorem witness_sound {i : Nat} {r : Nat × Nat} {p : Nat}
    (h : checkWitness i r p = true) :
    Completes cores[i]! (readWord p) ∧ SchurColoring 545 (readWord p) ∧
      Occurs (readWord p) r := by
  simp only [checkWitness, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  refine ⟨checkFixed_sound h.1.1.1, checkProper_sound h.1.1.2, h.1.2, ?_⟩
  intro e he
  simpa only [Bool.and_eq_true, beq_iff_eq] using List.all_eq_true.mp h.2 e he

private def word269 : Nat :=
  0x14886ca6dca451252288290db6db8488642443012db6db409152048a502dd6d9969a88b4d4456db6da3203119218886db6dd28416a420b520dd6db068450342285adb6ec40c962064a506db6d9a8994d44ca6a6dd6da229091148488adb6dd28232c4118da8db8a385052c28235b6dba0a40d05206829b75b6a9b0954d84aa5b6db611b210a59084eb6dbb422852114290db75b095a204ad10235b6db60a86485422429b6db74154da0aa6d85b75b211a090950484db6db2443013218098db6db068828364141b1b68b60a440

private theorem checked269 : checkWitness 2 (269, 0) word269 = true := by
  decide +kernel

private def word269via196 : Nat :=
  0x14886ca6dca451252288290db0cb84886424430129961b409152048a502db2d1969a88b4d44565b6da2203111218886cb6dd28416a420b520cb68a068450342281ad961c40c962064a502db2c1a8994d44ca6a65b2d222909114848865b45d28232c4118da8cb88b85046c2823594d960a40d0520682932d96a9b0954d84aa436db214b210a59084d865ba422852114290ca6cb095a204ad10235b6cb60a86405422029b6d974154da0aa6d85b2db211a090950484d865a2443013218098cb0db068828364141b1b68b60a440

private theorem checked269via196 : checkWitness 2 (269, 196) word269via196 = true := by
  decide +kernel

private def word257 : Nat :=
  0x805332d425221840299b0a06108aa028cd6602e04ec21172b22574c7518cba6114aa5ca8b85a2a0aa42a981ab1108d4415488553084642158453291252990aa829b086634cc95a30d0532e46152d17285256cc06990ba4236464434a05a321a8c20151891154d45481c44031aa6429908d301725281acc86910b76442c6533507232d114c29d90b46160ca688aa05a36406c34195032140c35180d44154a054a9886a322a222998cab19a8d061acb85570d7602ec65032b42322174b880a8a06108ca5a20186036056c2d1008

private theorem checked257 : checkWitness 3 (257, 0) word257 = true := by
  decide +kernel

private def word257via238 : Nat :=
  0x805332d425221840299b0a06108aa028cd6602e04ec01172b02174c7406cba6014aa5c20285a2a0aa42a901ab1108d44154885530846420484532912529900a829b086634c085a30d0532e44052d17285216cc02990ba4236464034a05a321a8c20151811154d45481c440322a6429908d2016e5281acc86810b66442c6533405232d114c29980346160ca6888805a36406c34190032140c35180d44154a054a9806a322a22299880319a8d061acb60570d6602ec65012b42322174b880a8a06108ca5a20186036056c2d1008

private theorem checked257via238 : checkWitness 3 (257, 238) word257via238 = true := by
  decide +kernel

private def word267 : Nat :=
  0x805332d425221840299b0a06108aa028cd6602e04ec01172b22174c7406cba6114aa5c20385a2a0aa42a901ab1108d44154885530846420484532912529900a829b086644c085a30d0532dc4052d17285216cc02990ba4234b64034a05a321aa420151011154d454814440322a6429908d2016cd281acc86810b66442c65334051b2d114c29980346160ca6888805a36406c34190032140c35180d44154a054a9806a322a222998c0319a8d061acb60570d6602ec65012b42322174b880a8a06108ca5a20186036056c2d1008

private theorem checked267 : checkWitness 3 (267, 0) word267 = true := by
  decide +kernel

private theorem singleton_rows :
    ∀ i ∈ List.range 23, i ≠ 2 → i ≠ 3 →
      ∀ r ∈ routeTable[i]!, ∀ s ∈ routeTable[i]!, s = r := by
  decide +kernel

/-- Every listed route has a proper witness. Pattern numbers in the catalogue
start at one and the index i starts at zero. -/
theorem route_attained {i : Nat} (hi : i < cores.length)
    {r : Nat × Nat} (hr : r ∈ routeTable[i]!) :
    ∃ w, Completes cores[i]! w ∧ SchurColoring 545 w ∧ Occurs w r := by
  by_cases h3 : i = 2
  · subst i
    change r ∈ [(269, 0), (269, 196)] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, witness_sound checked269⟩
    · exact ⟨_, witness_sound checked269via196⟩
  by_cases h4 : i = 3
  · subst i
    change r ∈ [(257, 0), (267, 0), (257, 238)] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, witness_sound checked257⟩
    · exact ⟨_, witness_sound checked267⟩
    · exact ⟨_, witness_sound checked257via238⟩
  have hmem : cores[i]! ∈ cores := by simp [hi]
  obtain ⟨w, hc, hp⟩ := proper_completion hmem
  obtain ⟨s, hs, ho, _⟩ := classify hp hi hc
  have hi' : i ∈ List.range 23 := List.mem_range.mpr (unit_domain.1 ▸ hi)
  rw [← singleton_rows i hi' h3 h4 r hr s hs]
  exact ⟨w, hc, hp, ho⟩

/-- The 26 entries classify exactly the attainable routes in each pattern. -/
theorem routeTable_exact {i : Nat} (hi : i < cores.length) (r : Nat × Nat) :
    r ∈ routeTable[i]! ↔
      ∃ w, Completes cores[i]! w ∧ SchurColoring 545 w ∧ Occurs w r := by
  refine ⟨route_attained hi, ?_⟩
  rintro ⟨w, hc, hp, hr⟩
  obtain ⟨s, hs, _, hu⟩ := classify hp hi hc
  rwa [hu r hr]

open ModularModel

private def hit (p x y : Nat) : Bool :=
  let w := readWord p
  w x == w y && w x == w (x + y - 546)

private theorem hit_of_pair {p x y : Nat} (h : ModularPair (readWord p) x y) :
    hit p x y = true := by
  simp only [hit, Bool.and_eq_true, beq_iff_eq]
  exact h.2.2.2.2

private theorem no_overlap :
    Row4.keep.all (fun r => !(hit word257 r.1 r.2.1 && hit word267 r.1 r.2.1)) = true := by
  decide +kernel

/-- For each pair of summands, one of the two plain witnesses for pattern 4
omits that pair. The two witnesses may have different routes. -/
theorem pattern4_no_common_sum (x y : Nat) :
    ∃ w, Completes cores[3]! w ∧ SchurColoring 545 w ∧ ¬ ModularPair w x y := by
  obtain ⟨hc, hp, _⟩ := witness_sound checked257
  obtain ⟨hd, hq, _⟩ := witness_sound checked267
  by_cases h : ModularPair (readWord word257) x y
  · refine ⟨_, hd, hq, ?_⟩
    intro h'
    obtain ⟨c, hm, _⟩ := (Row4.reduced_formula hc hp x y).mp h
    have hh := List.all_eq_true.mp no_overlap (x,y,c) hm
    simp [hit_of_pair h, hit_of_pair h'] at hh
  · exact ⟨_, hc, hp, h⟩

end ClassicalSchur.Locked545.ModularRoutes
