/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.SplitLossBins
import ClassicalSchur.ModularFamilies545

/-! Each tuple records x, y, the original colour, the new summand colour
and the new output colour. Every inner list contributes at most one pair.
The kernel checks coverage and all within-bin exclusions against the
original catalogue, so no assumption about the search is needed. -/

namespace ClassicalSchur.SplitLoss
open Locked545.ModularModel

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def bins1 : Bins := [
  [⟨182,383,5,5,0⟩, ⟨279,483,5,5,3⟩, ⟨428,483,5,5,3⟩],
  [⟨331,383,5,5,0⟩, ⟨331,433,5,5,4⟩, ⟨433,483,5,5,2⟩],
  [⟨330,383,5,5,1⟩, ⟨378,483,5,5,3⟩, ⟨379,383,5,5,3⟩, ⟨379,433,5,5,3⟩],
  [⟨231,483,5,5,0⟩, ⟨280,433,5,5,1⟩, ⟨383,480,5,5,0⟩, ⟨428,433,5,5,3⟩]]

private theorem check1 : checked Row1.narrow Row1.keep bins1 = true := by
  decide +kernel

private def bins2 : Bins := [
  [⟨331,383,5,5,0⟩, ⟨433,433,5,5,0⟩],
  [⟨182,383,5,5,0⟩, ⟨378,483,5,5,3⟩, ⟨383,483,5,5,0⟩],
  [⟨330,383,5,5,1⟩, ⟨379,383,5,5,3⟩, ⟨379,433,5,5,3⟩, ⟨428,433,5,5,3⟩, ⟨428,483,5,5,3⟩],
  [⟨231,483,5,5,0⟩, ⟨331,433,5,5,4⟩, ⟨383,480,5,5,0⟩, ⟨433,483,5,5,2⟩],
  [⟨279,483,5,5,3⟩, ⟨280,433,5,5,1⟩]]

private theorem check2 : checked Row2.narrow Row2.keep bins2 = true := by
  decide +kernel

private def bins3 : Bins := [
  [⟨222,529,3,3,0⟩, ⟨341,529,3,3,2⟩, ⟨397,397,3,3,1⟩],
  [⟨205,397,3,3,2⟩, ⟨397,490,3,3,0⟩],
  [⟨297,368,4,4,0⟩, ⟨361,434,4,4,3⟩],
  [⟨277,397,3,3,4⟩, ⟨297,361,4,4,0⟩, ⟨297,434,4,4,1⟩, ⟨368,427,4,4,3⟩]]

private theorem check3 : checked Row3.narrow Row3.keep bins3 = true := by
  decide +kernel

private def bins4 : Bins := [
  [⟨289,341,1,1,4⟩],
  [⟨257,355,3,4,3⟩, ⟨341,396,1,1,4⟩, ⟨396,473,4,4,0⟩],
  [⟨201,364,4,3,4⟩, ⟨242,323,4,0,4⟩, ⟨267,323,4,4,3⟩, ⟨267,502,4,4,0⟩, ⟨308,502,4,3,4⟩],
  [⟨257,308,4,3,4⟩, ⟨257,345,3,4,3⟩, ⟨257,364,3,4,3⟩, ⟨323,323,4,4,1⟩, ⟨323,487,4,0,4⟩],
  [⟨177,448,3,3,4⟩, ⟨177,467,3,3,2⟩, ⟨281,448,2,3,2⟩, ⟨343,380,3,3,1⟩, ⟨345,380,3,4,3⟩, ⟨364,380,3,4,3⟩, ⟨369,380,3,3,2⟩],
  [⟨238,364,3,4,3⟩, ⟨323,323,4,0,1⟩, ⟨323,323,4,0,4⟩, ⟨388,388,3,2,3⟩, ⟨388,448,2,3,2⟩, ⟨448,467,3,3,1⟩]]

private theorem check4 : checked Row4.narrow Row4.keep bins4 = true := by
  decide +kernel

private def bins5 : Bins := [
  [⟨182,485,1,1,2⟩],
  [⟨355,485,1,1,2⟩],
  [⟨461,461,2,2,1⟩],
  [⟨485,528,1,1,2⟩],
  [⟨90,485,1,1,4⟩, ⟨485,517,1,1,5⟩]]

private theorem check5 : checked Row5.narrow Row5.keep bins5 = true := by
  decide +kernel

private def bins6 : Bins := [
  [⟨281,307,2,2,0⟩],
  [⟨281,432,2,2,0⟩],
  [⟨398,477,3,3,1⟩],
  [⟨140,477,3,3,0⟩, ⟨475,477,3,3,1⟩]]

private theorem check6 : checked Row6.narrow Row6.keep bins6 = true := by
  decide +kernel

private def bins7 : Bins := [
  [⟨333,374,5,5,4⟩],
  [⟨421,509,0,0,2⟩],
  [⟨509,509,0,0,3⟩],
  [⟨266,333,5,5,0⟩, ⟨333,493,5,5,4⟩],
  [⟨282,367,3,3,4⟩, ⟨367,443,3,3,1⟩]]

private theorem check7 : checked Row7.narrow Row7.keep bins7 = true := by
  decide +kernel

private def bins8 : Bins := [
  [⟨323,349,2,2,0⟩, ⟨349,445,2,2,5⟩],
  [⟨323,516,2,2,0⟩, ⟨445,445,2,2,0⟩],
  [⟨445,542,2,2,1⟩]]

private theorem check8 : checked Row8.narrow Row8.keep bins8 = true := by
  decide +kernel

private def bins9 : Bins := [
  [⟨182,443,4,4,1⟩],
  [⟨313,421,4,4,2⟩, ⟨404,513,2,2,0⟩],
  [⟨61,513,2,2,0⟩, ⟨513,518,2,2,1⟩],
  [⟨313,443,4,4,1⟩, ⟨421,421,4,4,1⟩],
  [⟨139,421,4,4,3⟩, ⟨139,443,4,4,3⟩, ⟨443,510,4,4,0⟩],
  [⟨421,532,4,4,0⟩, ⟨443,444,4,4,1⟩]]

private theorem check9 : checked Row9.narrow Row9.keep bins9 = true := by
  decide +kernel

private def bins10 : Bins := [
  [⟨182,545,0,0,1⟩],
  [⟨337,545,0,0,1⟩],
  [⟨473,473,1,1,0⟩],
  [⟨492,545,0,0,1⟩],
  [⟨270,545,0,0,5⟩, ⟨277,545,0,0,3⟩]]

private theorem check10 : checked Row10.narrow Row10.keep bins10 = true := by
  decide +kernel

private def bins11 : Bins := [
  [⟨457,509,3,3,1⟩],
  [⟨225,376,1,1,5⟩, ⟨225,491,1,1,4⟩],
  [⟨243,358,1,1,5⟩, ⟨358,358,1,1,4⟩]]

private theorem check11 : checked Row11.narrow Row11.keep bins11 = true := by
  decide +kernel

private def bins12 : Bins := [
  [⟨182,431,0,0,1⟩],
  [⟨431,535,0,0,1⟩],
  [⟨187,431,0,0,4⟩, ⟨431,474,0,0,3⟩],
  [⟨243,341,1,1,2⟩, ⟨243,508,1,1,4⟩],
  [⟨292,292,1,1,2⟩, ⟨292,459,1,1,4⟩]]

private theorem check12 : checked Row12.narrow Row12.keep bins12 = true := by
  decide +kernel

private def bins13 : Bins := [
  [⟨182,503,4,4,2⟩],
  [⟨295,409,4,4,1⟩, ⟨386,405,1,1,5⟩],
  [⟨211,405,1,1,5⟩, ⟨405,476,1,1,2⟩],
  [⟨295,503,4,4,2⟩, ⟨409,409,4,4,2⟩],
  [⟨144,503,4,4,5⟩, ⟨238,409,4,4,5⟩, ⟨409,445,4,4,3⟩, ⟨445,503,4,4,3⟩],
  [⟨408,503,4,4,2⟩]]

private theorem check13 : checked Row13.narrow Row13.keep bins13 = true := by
  decide +kernel

private def bins14 : Bins := [
  [⟨96,487,1,1,0⟩, ⟨487,509,1,1,5⟩]]

private theorem check14 : checked Row14.narrow Row14.keep bins14 = true := by
  decide +kernel

private def bins15 : Bins := [
  [⟨182,521,4,4,1⟩],
  [⟨198,521,4,4,3⟩, ⟨373,521,4,4,2⟩],
  [⟨219,359,1,1,0⟩, ⟨219,514,1,1,2⟩],
  [⟨512,512,0,3,0⟩]]

private theorem check15 : checked Row15.narrow Row15.keep bins15 = true := by
  decide +kernel

private def bins16 : Bins := [
  [⟨182,545,0,0,1⟩],
  [⟨337,545,0,0,1⟩],
  [⟨492,545,0,0,1⟩],
  [⟨249,370,1,1,3⟩, ⟨249,473,1,1,4⟩],
  [⟨270,545,0,0,5⟩, ⟨277,545,0,0,3⟩]]

private theorem check16 : checked Row16.narrow Row16.keep bins16 = true := by
  decide +kernel

private def bins17 : Bins := [
  [⟨424,424,2,2,3⟩],
  [⟨218,451,5,5,2⟩, ⟨293,534,5,5,2⟩],
  [⟨193,451,5,5,1⟩, ⟨448,451,5,5,0⟩]]

private theorem check17 : checked Row17.narrow Row17.keep bins17 = true := by
  decide +kernel

private def bins18 : Bins := [
  [⟨387,496,3,3,4⟩, ⟨496,496,3,3,5⟩]]

private theorem check18 : checked Row18.narrow Row18.keep bins18 = true := by
  decide +kernel

private def bins19 : Bins := [
  [⟨282,367,4,4,2⟩, ⟨367,443,4,4,1⟩],
  [⟨162,421,0,0,1⟩, ⟨201,509,0,0,5⟩],
  [⟨201,382,0,0,1⟩, ⟨421,509,0,0,3⟩]]

private theorem check19 : checked Row19.narrow Row19.keep bins19 = true := by
  decide +kernel

private def bins20 : Bins := [
  [⟨131,445,4,4,1⟩, ⟨445,516,4,4,3⟩]]

private theorem check20 : checked Row20.narrow Row20.keep bins20 = true := by
  decide +kernel

private def bins21 : Bins := [
  [⟨430,430,4,4,5⟩],
  [⟨238,487,1,1,0⟩, ⟨367,487,1,1,3⟩, ⟨407,433,1,1,4⟩],
  [⟨179,433,1,1,3⟩, ⟨433,480,1,1,0⟩]]

private theorem check21 : checked Row21.narrow Row21.keep bins21 = true := by
  decide +kernel

private def bins22 : Bins := [
  [⟨182,407,3,3,4⟩],
  [⟨407,433,3,3,4⟩],
  [⟨227,457,4,4,1⟩, ⟨408,457,4,4,2⟩],
  [⟨283,407,3,3,2⟩, ⟨402,407,3,3,0⟩]]

private theorem check22 : checked Row22.narrow Row22.keep bins22 = true := by
  decide +kernel

private def bins23 : Bins := [
  ]

private theorem check23 : checked Row23.narrow Row23.keep bins23 = true := by
  decide +kernel

theorem covered (k : Fin 23) :
    ∃ bs, checked (catalogue k).masks (catalogue k).sums bs = true := by
  fin_cases k
  · exact ⟨bins1, check1⟩
  · exact ⟨bins2, check2⟩
  · exact ⟨bins3, check3⟩
  · exact ⟨bins4, check4⟩
  · exact ⟨bins5, check5⟩
  · exact ⟨bins6, check6⟩
  · exact ⟨bins7, check7⟩
  · exact ⟨bins8, check8⟩
  · exact ⟨bins9, check9⟩
  · exact ⟨bins10, check10⟩
  · exact ⟨bins11, check11⟩
  · exact ⟨bins12, check12⟩
  · exact ⟨bins13, check13⟩
  · exact ⟨bins14, check14⟩
  · exact ⟨bins15, check15⟩
  · exact ⟨bins16, check16⟩
  · exact ⟨bins17, check17⟩
  · exact ⟨bins18, check18⟩
  · exact ⟨bins19, check19⟩
  · exact ⟨bins20, check20⟩
  · exact ⟨bins21, check21⟩
  · exact ⟨bins22, check22⟩
  · exact ⟨bins23, check23⟩

end ClassicalSchur.SplitLoss
