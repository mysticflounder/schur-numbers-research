/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.UnitImages545

/-!
# The modular sums linking a double to site 364

A route is recorded as a pair (p,j). A zero second entry means that p
links directly to 364. Otherwise the two links pass through the reflected
pair j and 546-j. The search includes all 90 direct candidates and both
indirect candidates from the modular families catalogue.

The fixed sites usually settle the tests. Small trees inspect further
sites when needed. A branch is discarded only after checking an ordinary
monochromatic sum, including the case of equal summands.
-/

namespace ClassicalSchur.Locked545
namespace ModularRoutes

open ImageCheck

/-- The direct tests and the two possible detours under consideration. -/
def candidates : List (Nat × Nat) :=
  ((List.range 90).map fun i => (183 + i, 0)) ++ [(269, 196), (257, 238)]

/-- Each pair denotes the summands of a modular sum. -/
def legs (r : Nat × Nat) : List (Nat × Nat) :=
  let p := r.1
  let j := r.2
  (546 - p, 546 - p) ::
    if j = 0 then [(p, 364)] else [(p, 546 - j), (j, 364)]

/-- All the modular sums prescribed by the candidate have one colour each.
Different legs can have different colours. -/
def Occurs (w : Nat → Fin 6) (r : Nat × Nat) : Prop :=
  r ∈ candidates ∧ ∀ e ∈ legs r, w e.1 = w e.2 ∧ w e.1 = w ((e.1 + e.2) % 546)

theorem legs_wrap : ∀ r ∈ candidates, ∀ e ∈ legs r,
    1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 545 ∧ 546 < e.1 + e.2 := by
  decide +kernel

theorem occurs_rename (π : Equiv.Perm (Fin 6)) (w : Nat → Fin 6) (r : Nat × Nat) :
    Occurs (π ∘ w) r ↔ Occurs w r := by
  simp [Occurs]

private def readPin (m i : Nat) : Nat :=
  let d := ((m >>> (6 * i)) &&& 63).log2
  if d < 6 && m.testBit (6 * i + d) then d else 6

private theorem readPin_sound {w : Nat → Fin 6} {m i : Nat} (hm : Known m w)
    (h : readPin m i < 6) : (w i).val = readPin m i := by
  unfold readPin at h ⊢
  dsimp only at h ⊢
  split
  · rename_i he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hm _ _ he.1 he.2
  · split at h <;> simp_all

private def same (m x y : Nat) : Bool :=
  readPin m x < 6 && readPin m x == readPin m y

private def apart (m x y : Nat) : Bool :=
  readPin m x < 6 && readPin m y < 6 && readPin m x != readPin m y

private theorem same_sound {w : Nat → Fin 6} {m x y : Nat} (hm : Known m w)
    (h : same m x y = true) : w x = w y := by
  simp only [same, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact Fin.ext ((readPin_sound hm h.1).trans
    (h.2.trans (readPin_sound hm (h.2 ▸ h.1 : readPin m y < 6)).symm))

private theorem apart_sound {w : Nat → Fin 6} {m x y : Nat} (hm : Known m w)
    (h : apart m x y = true) : w x ≠ w y := by
  simp only [apart, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  intro he
  exact h.2 ((readPin_sound hm h.1.1).symm.trans
    ((congrArg Fin.val he).trans (readPin_sound hm h.1.2)))

private def blocked (r : Nat × Nat) (m : Nat) : Bool :=
  (legs r).any fun (x, y) =>
    let z := (x + y) % 546
    apart m x y || apart m x z || apart m y z

private theorem blocked_sound {w : Nat → Fin 6} {r : Nat × Nat} {m : Nat} (hm : Known m w)
    (h : blocked r m = true) : ¬ Occurs w r := by
  obtain ⟨⟨x, y⟩, he, hb⟩ := List.any_eq_true.mp h
  intro hr
  obtain ⟨hxy, hxz⟩ := hr.2 _ he
  simp only [Bool.or_eq_true] at hb
  rcases hb with (h | h) | h
  · exact apart_sound hm h hxy
  · exact apart_sound hm h hxz
  · exact apart_sound hm h (hxy.symm.trans hxz)

private def resolved (rs : List (Nat × Nat)) (m : Nat) : Bool :=
  rs.any fun r => candidates.contains r &&
    (legs r).all (fun (x,y) => same m x y && same m x ((x + y) % 546)) &&
    rs.all (fun s => s == r || blocked s m)

private theorem resolved_sound {w : Nat → Fin 6} {rs : List (Nat × Nat)} {m : Nat}
    (hm : Known m w) (h : resolved rs m = true) :
    ∃ r ∈ rs, Occurs w r ∧ ∀ s ∈ rs, Occurs w s → s = r := by
  obtain ⟨r, hr, ht⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at ht
  refine ⟨r, hr, ⟨ht.1.1, ?_⟩, ?_⟩
  · intro e he
    have hh := List.all_eq_true.mp ht.1.2 e he
    simp only [Bool.and_eq_true] at hh
    exact ⟨same_sound hm hh.1, same_sound hm hh.2⟩
  · intro s hs ho
    have hh := List.all_eq_true.mp ht.2 s hs
    simp only [Bool.or_eq_true] at hh
    rcases hh with he | hb
    · exact eq_of_beq he
    · exact (blocked_sound hm hb ho).elim

private inductive CaseTree where
  | done
  | clash (a b d : Nat)
  | branch (i : Nat) (t0 t1 t2 t3 t4 t5 : CaseTree)

private def verify (test : Nat → Bool) (m : Nat) : CaseTree → Bool
  | .done => test m
  | .clash a b d =>
    1 ≤ a && 1 ≤ b && a + b ≤ 545 && d < 6 &&
      m.testBit (6 * a + d) && m.testBit (6 * b + d) && m.testBit (6 * (a + b) + d)
  | .branch i t0 t1 t2 t3 t4 t5 =>
    verify test (addPin m i 0) t0 && verify test (addPin m i 1) t1 &&
    verify test (addPin m i 2) t2 && verify test (addPin m i 3) t3 &&
    verify test (addPin m i 4) t4 && verify test (addPin m i 5) t5

private theorem verify_sound {w : Nat → Fin 6} (hw : SchurColoring 545 w)
    {test : Nat → Bool} {Q : Prop} (ht : ∀ m, Known m w → test m = true → Q)
    {t : CaseTree} {m : Nat} (hm : Known m w) (h : verify test m t = true) : Q := by
  induction t generalizing m with
  | done => exact ht _ hm h
  | clash a b d =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hab⟩,hd⟩,h₁⟩,h₂⟩,h₃⟩ := h
    have h₁ := hm _ _ hd h₁
    have h₂ := hm _ _ hd h₂
    have h₃ := hm _ _ hd h₃
    exact (hw a b ha hb hab (Fin.ext (h₁.trans h₂.symm)) (Fin.ext (h₃.trans h₁.symm))).elim
  | branch i t0 t1 t2 t3 t4 t5 ih0 ih1 ih2 ih3 ih4 ih5 =>
    simp only [verify, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := h
    have hi := hm.addPin i
    have hl := (w i).isLt
    interval_cases (w i).val
    · exact ih0 hi h0
    · exact ih1 hi h1
    · exact ih2 hi h2
    · exact ih3 hi h3
    · exact ih4 hi h4
    · exact ih5 hi h5

private structure Certificate where
  witness : CaseTree
  exclusions : List ((Nat × Nat) × CaseTree)

private def checkRow (K : List Nat) (rs : List (Nat × Nat)) (cert : Certificate) : Bool :=
  let m := pinMask K
  verify (resolved rs) m cert.witness &&
    candidates.all fun r => rs.contains r || blocked r m ||
      cert.exclusions.any fun e => e.1 == r && verify (blocked r) m e.2

private theorem checkRow_sound {w : Nat → Fin 6} {K : List Nat} {rs : List (Nat × Nat)}
    (hw : SchurColoring 545 w) (hK : Completes K w)
    {cert : Certificate} (h : checkRow K rs cert = true) :
    ∃ r ∈ rs, Occurs w r ∧ ∀ s, Occurs w s → s = r := by
  have hm := known_pinMask hK
  simp only [checkRow, Bool.and_eq_true] at h
  obtain ⟨r, hr, ho, hu⟩ := verify_sound hw (fun _ => resolved_sound) hm h.1
  refine ⟨r, hr, ho, fun s hs => hu s ?_ hs⟩
  have hall := List.all_eq_true.mp h.2 s hs.1
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at hall
  rcases hall with (hmem | hb) | ⟨e, _, he, hc⟩
  · exact hmem
  · exact (blocked_sound hm hb hs).elim
  · exact (verify_sound hw (fun _ => blocked_sound) hm hc hs).elim

/-- Possible routes in the order of the 23 locked patterns. -/
def routeTable : List (List (Nat × Nat)) := [
  [(183, 0)],
  [(215, 0)],
  [(269, 0), (269, 196)],
  [(257, 0), (267, 0), (257, 238)],
  [(191, 0)],
  [(239, 0)],
  [(263, 0)],
  [(197, 0)],
  [(233, 0)],
  [(209, 0)],
  [(225, 0)],
  [(243, 0)],
  [(251, 0)],
  [(227, 0)],
  [(219, 0)],
  [(249, 0)],
  [(207, 0)],
  [(237, 0)],
  [(201, 0)],
  [(185, 0)],
  [(255, 0)],
  [(213, 0)],
  [(261, 0)]]

private def cert1 : Certificate :=
  ⟨.done, [
    ((198, 0), (.branch 198 (.clash 198 198 0) .done (.clash 99 99 2) .done (.clash 198 293 4) (.clash 198 327 5))),
    ((210, 0), (.branch 210 (.clash 210 302 0) .done (.clash 210 237 2) .done (.clash 105 105 4) (.clash 210 210 5))),
    ((216, 0), (.branch 216 (.clash 216 314 0) (.clash 108 108 1) (.clash 216 216 2) .done (.clash 216 243 4) .done)),
    ((218, 0), (.branch 218 (.clash 109 109 0) (.clash 218 288 1) (.clash 218 237 2) (.clash 218 218 3) .done .done)),
    ((224, 0), (.branch 224 (.clash 224 224 0) (.clash 224 234 1) .done (.clash 224 264 3) (.clash 112 112 4) .done)),
    ((231, 0), (.branch 49 (.clash 49 49 0) .done (.clash 49 465 2) (.clash 49 386 3) .done (.clash 49 477 5))),
    ((233, 0), (.branch 233 (.clash 233 215 0) .done (.clash 233 309 2) .done (.clash 233 261 4) (.clash 233 278 5))),
    ((245, 0), (.branch 245 (.clash 245 244 0) .done (.clash 245 245 2) .done (.clash 193 52 4) (.clash 245 281 5)))]⟩

private theorem row1 : checkRow cores[0]! routeTable[0]! cert1 = true := by
  decide +kernel

private def cert2 : Certificate :=
  ⟨.done, [
    ((210, 0), (.branch 210 (.clash 210 302 0) .done (.clash 210 237 2) .done (.clash 105 105 4) (.clash 210 210 5))),
    ((226, 0), (.branch 226 .done (.clash 226 305 1) (.clash 226 309 2) (.clash 113 113 3) (.clash 226 226 4) .done)),
    ((231, 0), (.branch 231 (.clash 231 314 0) (.clash 231 231 1) (.clash 231 259 2) .done (.clash 231 306 4) .done)),
    ((272, 0), (.branch 272 (.clash 136 136 0) (.clash 272 272 1) .done (.clash 272 146 3) (.clash 272 215 4) .done))]⟩

private theorem row2 : checkRow cores[1]! routeTable[1]! cert2 = true := by
  decide +kernel

private def cert3 : Certificate :=
  ⟨(.branch 269
     (.clash 269 151 0)
     (.branch 196
       (.clash 196 191 0)
       (.clash 196 73 1)
       (.clash 196 258 2)
       (.clash 196 342 3)
       .done
       (.clash 98 98 5))
     (.clash 269 69 2)
     (.clash 269 269 3)
     .done
     (.clash 269 188 5)), [
    ((196, 0), (.branch 154 (.clash 154 373 0) (.clash 154 154 1) (.clash 77 77 2) .done (.clash 154 353 4) .done)),
    ((199, 0), (.branch 17 .done (.clash 17 506 1) .done (.clash 17 17 3) (.clash 17 408 4) (.clash 17 334 5))),
    ((203, 0), (.branch 203 (.clash 203 242 0) .done (.clash 203 244 2) .done (.clash 189 14 4) (.clash 203 203 5))),
    ((224, 0), (.branch 224 (.clash 198 26 0) .done (.clash 224 230 2) .done (.clash 224 279 4) (.clash 224 224 5))),
    ((227, 0), (.branch 227 (.clash 227 300 0) .done (.clash 227 227 2) .done (.clash 227 267 4) (.clash 227 221 5)))]⟩

private theorem row3 : checkRow cores[2]! routeTable[2]! cert3 = true := by
  decide +kernel

private def cert4 : Certificate :=
  ⟨(.branch 289
     (.clash 289 241 0)
     (.branch 237
       (.clash 237 241 0)
       (.clash 237 289 1)
       (.clash 237 271 2)
       (.clash 237 208 3)
       (.branch 309
         (.clash 241 68 0)
         (.clash 289 20 1)
         (.clash 271 38 2)
         (.clash 208 101 3)
         (.branch 441
           (.clash 387 54 0)
           (.clash 289 152 1)
           (.clash 403 38 2)
           (.clash 441 80 3)
           (.branch 364
             (.clash 364 142 0)
             (.branch 182
               (.clash 182 241 0)
               (.clash 182 182 1)
               (.clash 182 256 2)
               (.branch 238
                 (.clash 238 3 0)
                 (.clash 238 276 1)
                 (.clash 238 190 2)
                 (.clash 182 56 3)
                 (.branch 257
                   (.clash 257 3 0)
                   (.clash 257 257 1)
                   (.clash 257 234 2)
                   (.clash 182 75 3)
                   (.clash 238 19 4)
                   (.clash 257 213 5))
                 (.clash 119 119 5))
               (.clash 182 85 4)
               (.clash 91 91 5))
             (.clash 364 127 2)
             (.branch 308
               (.clash 308 178 0)
               (.clash 308 193 1)
               (.clash 308 183 2)
               (.clash 308 56 3)
               (.branch 22
                 (.branch 44
                   (.clash 22 22 0)
                   (.clash 44 498 1)
                   (.clash 44 491 2)
                   (.branch 73
                     (.clash 73 423 0)
                     (.branch 182
                       (.clash 182 241 0)
                       (.branch 202
                         (.clash 202 202 0)
                         (.clash 182 20 1)
                         (.clash 202 283 2)
                         (.clash 101 101 3)
                         (.branch 223
                           (.branch 284
                             (.clash 142 142 0)
                             (.branch 344
                               (.clash 172 172 0)
                               (.clash 344 182 1)
                               (.clash 344 197 2)
                               (.clash 344 101 3)
                               (.branch 524
                                 (.branch 257
                                   (.clash 257 3 0)
                                   (.clash 257 257 1)
                                   (.clash 257 234 2)
                                   .done
                                   (.branch 238
                                     (.clash 238 286 0)
                                     (.clash 238 276 1)
                                     (.clash 238 190 2)
                                     .done
                                     (.clash 238 19 4)
                                     (.clash 119 119 5))
                                   (.clash 257 213 5))
                                 (.clash 524 18 1)
                                 (.clash 524 11 2)
                                 (.clash 499 25 3)
                                 (.clash 308 216 4)
                                 (.clash 433 91 5))
                               (.clash 344 175 5))
                             (.clash 284 131 2)
                             (.clash 284 80 3)
                             (.clash 267 17 4)
                             (.clash 274 10 5))
                           (.clash 223 182 1)
                           (.clash 223 312 2)
                           (.clash 223 230 3)
                           (.clash 223 85 4)
                           (.clash 213 10 5))
                         (.clash 202 272 5))
                       (.clash 182 256 2)
                       (.clash 182 182 3)
                       (.clash 182 85 4)
                       (.clash 91 91 5))
                     (.clash 73 349 2)
                     (.clash 73 44 3)
                     (.clash 73 73 4)
                     (.clash 73 463 5))
                   (.clash 44 264 4)
                   (.clash 44 44 5))
                 (.clash 22 520 1)
                 (.clash 11 11 2)
                 (.clash 22 499 3)
                 (.clash 22 308 4)
                 (.clash 22 433 5))
               (.clash 154 154 5))
             (.branch 279
               .done
               (.clash 279 235 1)
               (.clash 279 256 2)
               (.clash 279 220 3)
               (.clash 279 85 4)
               (.clash 279 154 5))
             (.clash 364 173 5))
           (.clash 441 91 5))
         (.clash 309 154 5))
       (.clash 237 237 5))
     (.clash 289 246 2)
     (.branch 73
       (.clash 73 423 0)
       (.branch 177
         (.clash 142 35 0)
         (.branch 182
           (.clash 182 241 0)
           (.branch 364
             (.clash 364 142 0)
             (.clash 182 182 1)
             (.clash 364 127 2)
             (.clash 289 75 3)
             (.branch 345
               (.clash 305 40 0)
               (.clash 345 139 1)
               (.clash 345 190 2)
               (.clash 289 56 3)
               (.clash 345 19 4)
               (.clash 345 162 5))
             (.clash 364 173 5))
           (.clash 182 256 2)
           (.clash 182 289 3)
           (.clash 182 85 4)
           (.clash 91 91 5))
         (.clash 177 331 2)
         (.clash 177 289 3)
         (.clash 177 177 4)
         (.clash 177 231 5))
       (.clash 73 349 2)
       (.clash 73 289 3)
       (.clash 73 73 4)
       (.clash 73 463 5))
     (.branch 7
       (.clash 7 423 0)
       (.branch 22
         (.branch 238
           (.clash 238 22 0)
           (.clash 238 276 1)
           (.clash 238 190 2)
           (.branch 73
             (.clash 73 423 0)
             (.branch 182
               (.clash 182 241 0)
               (.branch 202
                 (.clash 202 202 0)
                 (.clash 182 20 1)
                 (.clash 202 283 2)
                 (.clash 101 101 3)
                 (.branch 308
                   (.clash 308 178 0)
                   (.clash 308 193 1)
                   (.clash 308 183 2)
                   (.branch 364
                     (.clash 364 142 0)
                     (.clash 182 182 1)
                     (.clash 364 127 2)
                     (.clash 308 56 3)
                     (.branch 279
                       .done
                       (.clash 279 235 1)
                       (.clash 279 256 2)
                       (.clash 279 220 3)
                       (.clash 279 85 4)
                       (.clash 279 154 5))
                     (.clash 364 173 5))
                   (.clash 289 19 4)
                   (.clash 154 154 5))
                 (.clash 202 272 5))
               (.clash 182 256 2)
               (.clash 182 56 3)
               (.clash 182 85 4)
               (.clash 91 91 5))
             (.clash 73 349 2)
             (.clash 73 165 3)
             (.clash 73 73 4)
             (.clash 73 463 5))
           (.clash 238 289 4)
           (.clash 119 119 5))
         (.clash 22 520 1)
         (.clash 11 11 2)
         (.clash 22 499 3)
         (.clash 22 267 4)
         (.clash 22 433 5))
       (.clash 7 415 2)
       (.clash 7 483 3)
       (.clash 7 282 4)
       (.clash 7 7 5))
     (.clash 289 138 5)), [
    ((185, 0), (.branch 364 (.clash 364 142 0) .done (.clash 364 127 2) .done .done (.clash 364 173 5))),
    ((186, 0), (.branch 186 .done (.clash 186 221 1) (.clash 186 349 2) (.clash 93 93 3) .done (.clash 186 333 5))),
    ((188, 0), (.branch 188 (.clash 172 16 0) .done (.clash 188 188 2) (.clash 188 179 3) (.clash 94 94 4) .done)),
    ((189, 0), (.branch 7 (.clash 7 423 0) .done (.clash 7 415 2) (.clash 7 483 3) .done (.clash 7 7 5))),
    ((191, 0), (.branch 364 (.clash 364 142 0) .done (.clash 364 127 2) .done .done (.clash 364 173 5))),
    ((196, 0), (.branch 196 (.clash 196 178 0) .done (.clash 196 312 2) (.clash 196 249 3) .done (.clash 196 196 5))),
    ((201, 0), (.branch 345 (.clash 305 40 0) (.clash 345 139 1) (.clash 345 190 2) .done .done (.clash 345 162 5))),
    ((202, 0), (.branch 344 (.clash 172 172 0) .done (.clash 344 197 2) (.clash 344 101 3) .done (.clash 344 175 5))),
    ((203, 0), (.branch 203
       (.clash 203 214 0)
       (.clash 203 325 1)
       (.branch 21 .done .done (.clash 21 21 2) (.clash 21 445 3) (.clash 21 497 4) (.clash 21 371 5))
       (.branch 21 .done .done (.clash 21 21 2) (.clash 21 445 3) (.clash 21 497 4) (.clash 21 371 5))
       (.clash 203 203 4)
       (.clash 203 333 5))),
    ((204, 0), (.branch 204
       (.branch 364 (.clash 364 142 0) .done (.clash 364 127 2) .done .done (.clash 364 173 5))
       (.branch 22 .done (.clash 22 520 1) (.clash 11 11 2) (.clash 22 499 3) .done (.clash 22 433 5))
       (.clash 102 102 2)
       (.clash 204 249 3)
       (.clash 204 334 4)
       (.clash 204 204 5))),
    ((205, 0), (.branch 205
       (.branch 23 (.clash 23 511 0) .done (.clash 23 485 2) (.clash 23 471 3) .done (.clash 23 23 5))
       (.clash 205 205 1)
       (.branch 23 (.clash 23 511 0) .done (.clash 23 485 2) (.clash 23 471 3) .done (.clash 23 23 5))
       (.clash 205 335 3)
       (.clash 205 324 4)
       (.clash 205 302 5))),
    ((207, 0), (.branch 339 (.clash 339 195 0) .done (.clash 339 183 2) .done .done (.clash 339 119 5))),
    ((218, 0), (.branch 218 (.clash 218 260 0) .done (.clash 218 290 2) (.clash 218 211 3) (.clash 218 218 4) .done)),
    ((223, 0), (.branch 364 (.clash 364 142 0) .done (.clash 364 127 2) .done .done (.clash 364 173 5))),
    ((224, 0), (.branch 224 .done .done (.clash 112 112 2) (.clash 224 316 3) (.clash 224 294 4) (.clash 224 231 5))),
    ((232, 0), (.branch 232 (.clash 116 116 0) .done (.clash 232 290 2) (.clash 232 232 3) .done (.clash 232 231 5))),
    ((237, 0), (.branch 237 (.clash 237 241 0) .done (.clash 237 271 2) (.clash 237 208 3) .done (.clash 237 237 5))),
    ((238, 0), (.branch 308
       (.clash 308 178 0)
       (.clash 308 193 1)
       (.clash 308 183 2)
       (.branch 364 (.clash 364 142 0) .done (.clash 364 127 2) (.clash 308 56 3) .done (.clash 364 173 5))
       (.branch 70 (.clash 35 35 0) .done (.clash 70 438 2) (.clash 70 429 3) (.clash 70 70 4) .done)
       (.clash 154 154 5))),
    ((240, 0), (.branch 240 (.clash 240 266 0) .done .done (.clash 240 240 3) (.clash 120 120 4) (.clash 231 9 5))),
    ((242, 0), (.branch 364 (.clash 364 142 0) .done (.clash 364 127 2) .done .done (.clash 364 173 5))),
    ((243, 0), (.branch 243 (.clash 243 243 0) .done (.clash 131 112 2) (.clash 243 297 3) .done (.clash 243 231 5))),
    ((248, 0), (.branch 298 (.clash 298 142 0) .done (.clash 298 127 2) .done .done (.clash 298 157 5))),
    ((262, 0), (.branch 284
       (.clash 142 142 0)
       (.branch 22 .done (.clash 22 520 1) (.clash 11 11 2) (.clash 22 499 3) .done (.clash 22 433 5))
       (.clash 284 131 2)
       (.branch 364 (.clash 364 142 0) .done (.clash 364 127 2) (.clash 284 80 3) .done (.clash 364 173 5))
       (.clash 267 17 4)
       (.clash 274 10 5))),
    ((265, 0), (.branch 265 (.clash 265 265 0) (.clash 245 20 1) .done .done (.clash 265 268 4) (.clash 265 272 5)))]⟩

private theorem row4 : checkRow cores[3]! routeTable[3]! cert4 = true := by
  decide +kernel

private def cert5 : Certificate :=
  ⟨.done, [
    ((196, 0), (.branch 154 .done .done (.clash 154 154 2) (.clash 154 275 3) (.clash 154 253 4) (.clash 77 77 5))),
    ((203, 0), (.branch 203 (.clash 203 203 0) .done .done (.clash 194 9 3) (.clash 203 326 4) (.clash 203 255 5))),
    ((224, 0), (.branch 224 (.clash 224 224 0) .done .done (.clash 224 199 3) (.clash 224 312 4) (.clash 224 250 5)))]⟩

private theorem row5 : checkRow cores[4]! routeTable[4]! cert5 = true := by
  decide +kernel

private def cert6 : Certificate :=
  ⟨.done, [
    ((187, 0), (.branch 187 (.clash 187 187 0) (.clash 187 334 1) .done (.clash 187 354 3) .done (.clash 187 344 5))),
    ((201, 0), (.branch 201 .done (.clash 201 222 1) .done (.clash 201 239 3) (.clash 201 311 4) (.clash 201 201 5))),
    ((208, 0), (.branch 208 .done (.clash 208 318 1) .done (.clash 104 104 3) (.clash 208 208 4) (.clash 208 298 5))),
    ((231, 0), (.branch 49 .done (.clash 49 472 1) .done (.clash 49 440 3) (.clash 49 387 4) (.clash 49 49 5))),
    ((265, 0), (.branch 265 (.clash 265 275 0) .done (.clash 265 265 2) (.clash 265 262 3) .done (.clash 265 164 5))),
    ((266, 0), (.branch 266 .done (.clash 266 228 1) .done (.clash 266 229 3) (.clash 266 236 4) (.clash 266 266 5)))]⟩

private theorem row6 : checkRow cores[5]! routeTable[5]! cert6 = true := by
  decide +kernel

private def cert7 : Certificate :=
  ⟨.done, [
    ((229, 0), (.branch 229 .done (.clash 229 253 1) (.clash 229 301 2) .done (.clash 229 229 4) (.clash 148 81 5))),
    ((254, 0), (.branch 254 (.clash 254 291 0) (.clash 254 248 1) .done .done (.clash 254 254 4) (.clash 127 127 5))),
    ((266, 0), (.branch 84 .done (.clash 84 452 1) (.clash 84 455 2) .done (.clash 42 42 4) (.clash 69 15 5)))]⟩

private theorem row7 : checkRow cores[6]! routeTable[6]! cert7 = true := by
  decide +kernel

private def cert8 : Certificate :=
  ⟨.done, [
    ((202, 0), (.branch 202 .done (.clash 101 101 1) .done (.clash 202 339 3) (.clash 202 326 4) (.clash 202 202 5))),
    ((208, 0), (.branch 208 .done (.clash 208 208 1) .done (.clash 208 333 3) (.clash 156 52 4) (.clash 104 104 5))),
    ((223, 0), (.branch 41 .done (.clash 41 426 1) .done (.clash 41 41 3) (.clash 41 494 4) (.clash 26 15 5))),
    ((237, 0), (.branch 55 .done (.clash 55 55 1) .done (.clash 55 322 3) (.clash 55 306 4) (.clash 55 387 5)))]⟩

private theorem row8 : checkRow cores[7]! routeTable[7]! cert8 = true := by
  decide +kernel

private def cert9 : Certificate :=
  ⟨.done, [
    ((210, 0), (.branch 210 (.clash 210 276 0) .done (.clash 210 333 2) (.clash 210 8 3) .done (.clash 105 105 5))),
    ((235, 0), (.branch 53 (.clash 53 433 0) (.clash 53 53 1) (.clash 53 311 2) .done .done (.clash 53 388 5))),
    ((250, 0), (.branch 250 (.clash 250 236 0) .done (.clash 250 250 2) (.clash 125 125 3) .done (.clash 250 279 5)))]⟩

private theorem row9 : checkRow cores[8]! routeTable[8]! cert9 = true := by
  decide +kernel

private def cert10 : Certificate :=
  ⟨.done, [
    ((189, 0), (.branch 189 .done (.clash 189 342 1) (.clash 189 230 2) .done (.clash 189 300 4) (.clash 189 189 5))),
    ((206, 0), (.branch 206 .done (.clash 206 325 1) .done (.clash 206 330 3) (.clash 103 103 4) (.clash 206 206 5))),
    ((245, 0), (.branch 245 .done .done (.clash 245 245 2) (.clash 245 219 3) (.clash 224 21 4) (.clash 245 251 5)))]⟩

private theorem row10 : checkRow cores[9]! routeTable[9]! cert10 = true := by
  decide +kernel

private def cert11 : Certificate :=
  ⟨.done, [
    ((191, 0), (.branch 191 .done (.clash 191 265 1) (.clash 191 244 2) (.clash 151 40 3) (.clash 191 303 4) .done)),
    ((259, 0), (.branch 77 .done (.clash 77 77 1) (.clash 77 401 2) (.clash 77 461 3) .done (.clash 77 389 5))),
    ((271, 0), (.branch 89 .done (.clash 89 444 1) (.clash 50 39 2) (.clash 89 89 3) (.clash 89 437 4) .done))]⟩

private theorem row11 : checkRow cores[10]! routeTable[10]! cert11 = true := by
  decide +kernel

private def cert12 : Certificate :=
  ⟨.done, [
    ((184, 0), (.branch 184 .done (.clash 184 184 1) (.clash 184 323 2) (.clash 92 92 3) (.clash 184 251 4) .done)),
    ((187, 0), (.branch 187 .done (.clash 187 243 1) (.clash 187 356 2) .done (.clash 187 187 4) (.clash 187 314 5))),
    ((194, 0), (.branch 194 .done (.clash 97 97 1) .done (.clash 194 256 3) (.clash 194 194 4) (.clash 194 261 5))),
    ((203, 0), (.branch 203 (.clash 203 321 0) (.clash 203 322 1) (.clash 203 239 2) .done .done (.clash 203 203 5))),
    ((207, 0), (.branch 207 .done (.clash 207 207 1) .done (.clash 207 208 3) (.clash 207 270 4) (.clash 207 304 5))),
    ((252, 0), (.branch 252 (.clash 252 252 0) (.clash 252 269 1) (.clash 252 190 2) .done .done (.clash 252 261 5))),
    ((259, 0), (.branch 259 (.clash 259 278 0) (.clash 259 259 1) .done .done (.clash 259 219 4) (.clash 259 242 5)))]⟩

private theorem row12 : checkRow cores[11]! routeTable[11]! cert12 = true := by
  decide +kernel

private def cert13 : Certificate :=
  ⟨.done, [
    ((245, 0), (.branch 63 (.clash 63 280 0) (.clash 63 373 1) (.clash 63 468 2) .done .done (.clash 63 63 5))),
    ((252, 0), (.branch 252 (.clash 252 203 0) (.clash 252 261 1) .done (.clash 252 243 3) .done (.clash 126 126 5)))]⟩

private theorem row13 : checkRow cores[12]! routeTable[12]! cert13 = true := by
  decide +kernel

private def cert14 : Certificate :=
  ⟨.done, [
    ((241, 0), (.branch 241 (.clash 241 232 0) .done (.clash 241 241 2) .done (.clash 241 260 4) (.clash 241 203 5))),
    ((253, 0), (.branch 253 (.clash 253 220 0) .done (.clash 253 213 2) (.clash 253 253 3) (.clash 253 222 4) .done))]⟩

private theorem row14 : checkRow cores[13]! routeTable[13]! cert14 = true := by
  decide +kernel

private def cert15 : Certificate :=
  ⟨.done, [
    ((189, 0), (.branch 189 (.clash 189 356 0) (.clash 189 355 1) .done (.clash 189 189 3) .done (.clash 189 256 5))),
    ((228, 0), (.branch 228 (.clash 228 275 0) (.clash 228 228 1) .done .done (.clash 114 114 4) (.clash 228 170 5))),
    ((247, 0), (.branch 247 (.clash 247 247 0) (.clash 247 297 1) (.clash 247 261 2) (.clash 247 280 3) .done .done))]⟩

private theorem row15 : checkRow cores[14]! routeTable[14]! cert15 = true := by
  decide +kernel

private def cert16 : Certificate :=
  ⟨.done, [
    ((189, 0), (.branch 189 .done (.clash 189 325 1) (.clash 189 230 2) .done (.clash 189 300 4) (.clash 189 189 5))),
    ((196, 0), (.branch 196 .done (.clash 196 318 1) (.clash 105 91 2) .done (.clash 196 196 4) (.clash 98 98 5))),
    ((220, 0), (.branch 220 .done (.clash 220 220 1) .done (.clash 220 274 3) (.clash 220 195 4) (.clash 110 110 5))),
    ((259, 0), (.branch 259 .done (.clash 259 284 1) (.clash 259 242 2) (.clash 259 259 3) (.clash 259 260 4) .done)),
    ((266, 0), (.branch 266 .done (.clash 266 266 1) .done (.clash 133 133 3) (.clash 266 195 4) (.clash 266 251 5))),
    ((269, 196), (.branch 73
       (.clash 73 73 0)
       (.branch 269 .done (.clash 269 239 1) (.clash 269 237 2) (.clash 269 269 3) (.clash 269 140 4) .done)
       (.clash 73 455 2)
       (.branch 269 .done (.clash 269 239 1) (.clash 269 237 2) (.clash 269 269 3) (.clash 269 140 4) .done)
       (.clash 73 374 4)
       (.clash 73 432 5)))]⟩

private theorem row16 : checkRow cores[15]! routeTable[15]! cert16 = true := by
  decide +kernel

private def cert17 : Certificate :=
  ⟨.done, [
    ((193, 0), (.branch 193 .done (.clash 193 193 1) (.clash 193 311 2) (.clash 193 283 3) (.clash 193 254 4) .done)),
    ((231, 0), (.branch 231 (.clash 231 231 0) .done (.clash 231 304 2) (.clash 231 166 3) (.clash 231 238 4) .done)),
    ((237, 0), (.branch 237 (.clash 237 179 0) (.clash 237 261 1) (.clash 237 237 2) .done (.clash 237 232 4) .done)),
    ((253, 0), (.branch 253 .done .done (.clash 253 288 2) (.clash 253 227 3) (.clash 136 117 4) (.clash 253 253 5)))]⟩

private theorem row17 : checkRow cores[16]! routeTable[16]! cert17 = true := by
  decide +kernel

private def cert18 : Certificate :=
  ⟨.done, [
    ((217, 0), (.branch 35 .done (.clash 35 478 1) (.clash 35 506 2) (.clash 35 35 3) (.clash 35 501 4) .done)),
    ((229, 0), (.branch 229 .done (.clash 229 229 1) (.clash 190 39 2) (.clash 229 306 3) .done (.clash 229 281 5))),
    ((257, 0), (.branch 257 .done (.clash 257 287 1) (.clash 257 274 2) (.clash 257 227 3) .done (.clash 257 261 5)))]⟩

private theorem row18 : checkRow cores[17]! routeTable[17]! cert18 = true := by
  decide +kernel

private def cert19 : Certificate :=
  ⟨.done, [
    ((203, 0), (.branch 21 (.clash 21 524 0) .done (.clash 21 21 2) (.clash 21 518 3) .done (.clash 21 496 5)))]⟩

private theorem row19 : checkRow cores[18]! routeTable[18]! cert19 = true := by
  decide +kernel

private def cert20 : Certificate :=
  ⟨.done, [
    ((183, 0), (.branch 183 (.clash 183 185 0) (.clash 183 339 1) (.clash 183 183 2) (.clash 183 227 3) .done .done)),
    ((211, 0), (.branch 211 (.clash 211 306 0) .done (.clash 211 328 2) (.clash 211 324 3) .done (.clash 211 211 5))),
    ((266, 0), (.branch 84 (.clash 84 321 0) (.clash 84 393 1) (.clash 84 455 2) (.clash 42 42 3) .done .done))]⟩

private theorem row20 : checkRow cores[19]! routeTable[19]! cert20 = true := by
  decide +kernel

private def cert21 : Certificate :=
  ⟨.done, [
    ((217, 0), (.branch 217 .done .done (.clash 217 322 2) (.clash 217 217 3) (.clash 217 298 4) (.clash 217 225 5))),
    ((238, 0), (.branch 238 (.clash 238 154 0) .done (.clash 147 91 2) .done (.clash 119 119 4) (.clash 238 238 5))),
    ((245, 0), (.branch 245 .done (.clash 245 299 1) (.clash 245 257 2) (.clash 245 285 3) (.clash 245 245 4) .done)),
    ((256, 0), (.branch 256 (.clash 128 128 0) .done .done (.clash 256 285 3) (.clash 256 256 4) (.clash 256 220 5))),
    ((258, 0), (.branch 258 .done (.clash 258 286 1) (.clash 129 129 2) .done (.clash 258 258 4) (.clash 258 267 5)))]⟩

private theorem row21 : checkRow cores[20]! routeTable[20]! cert21 = true := by
  decide +kernel

private def cert22 : Certificate :=
  ⟨.done, [
    ((206, 0), (.branch 206 (.clash 206 192 0) (.clash 206 249 1) (.clash 206 206 2) .done (.clash 103 103 4) .done)),
    ((216, 0), (.branch 216 .done (.clash 216 327 1) (.clash 216 298 2) .done (.clash 108 108 4) (.clash 216 216 5))),
    ((220, 0), (.branch 106 (.clash 106 284 0) (.clash 106 106 1) (.clash 106 393 2) (.clash 53 53 3) .done .done)),
    ((224, 0), (.branch 42 .done (.clash 42 406 1) .done (.clash 42 42 3) (.clash 42 496 4) (.clash 21 21 5))),
    ((245, 0), (.branch 63 (.clash 63 63 0) (.clash 63 385 1) .done .done (.clash 63 468 4) (.clash 63 362 5)))]⟩

private theorem row22 : checkRow cores[21]! routeTable[21]! cert22 = true := by
  decide +kernel

private def cert23 : Certificate :=
  ⟨.done, [
    ((210, 0), (.branch 210 (.clash 210 306 0) (.clash 210 210 1) (.clash 105 105 2) .done .done (.clash 210 212 5))),
    ((224, 0), (.branch 224 (.clash 224 224 0) .done (.clash 112 112 2) (.clash 224 214 3) (.clash 224 216 4) .done)),
    ((226, 0), (.branch 94 .done (.clash 47 47 1) .done (.clash 94 425 3) (.clash 94 433 4) (.clash 94 94 5))),
    ((231, 0), (.branch 49 (.clash 49 49 0) (.clash 49 495 1) .done (.clash 49 482 3) .done (.clash 49 344 5))),
    ((245, 0), (.branch 245 (.clash 245 298 0) (.clash 245 295 1) (.clash 245 278 2) .done .done (.clash 245 245 5))),
    ((247, 0), (.branch 247 (.clash 247 298 0) .done (.clash 247 247 2) (.clash 247 284 3) (.clash 247 216 4) .done))]⟩

private theorem row23 : checkRow cores[22]! routeTable[22]! cert23 = true := by
  decide +kernel

private theorem certified (i : Nat) (hi : i < 23) :
    ∃ cert, checkRow cores[i]! routeTable[i]! cert = true := by
  interval_cases i
  · exact ⟨_, row1⟩
  · exact ⟨_, row2⟩
  · exact ⟨_, row3⟩
  · exact ⟨_, row4⟩
  · exact ⟨_, row5⟩
  · exact ⟨_, row6⟩
  · exact ⟨_, row7⟩
  · exact ⟨_, row8⟩
  · exact ⟨_, row9⟩
  · exact ⟨_, row10⟩
  · exact ⟨_, row11⟩
  · exact ⟨_, row12⟩
  · exact ⟨_, row13⟩
  · exact ⟨_, row14⟩
  · exact ⟨_, row15⟩
  · exact ⟨_, row16⟩
  · exact ⟨_, row17⟩
  · exact ⟨_, row18⟩
  · exact ⟨_, row19⟩
  · exact ⟨_, row20⟩
  · exact ⟨_, row21⟩
  · exact ⟨_, row22⟩
  · exact ⟨_, row23⟩

/-- Pattern numbers in the catalogue start at one, while the list index here
starts at zero. The route is unique among all 92 tests, including those
outside the listed row. -/
theorem classify {w : Nat → Fin 6} (hw : SchurColoring 545 w)
    {i : Nat} (hi : i < cores.length) (hK : Completes cores[i]! w) :
    ∃ r ∈ routeTable[i]!, Occurs w r ∧ ∀ s, Occurs w s → s = r := by
  have hl : cores.length = 23 := by decide +kernel
  obtain ⟨_, hc⟩ := certified i (by omega)
  exact checkRow_sound hw hK hc

/-- The table uses the 24 possible first coordinates from the catalogue. -/
theorem routeTable_parameters :
    (routeTable.flatten.map Prod.fst).dedup.length = 24 ∧
    ∀ r ∈ routeTable.flatten, 183 ≤ r.1 ∧ r.1 ≤ 272 ∧ r.1.Coprime 182 ∧ r.1 % 3 ≠ 1 := by
  decide +kernel

/-- The double on the first leg forces a split complementary pair. -/
theorem Occurs.split {w : Nat → Fin 6} {r : Nat × Nat} (h : Occurs w r)
    (hw : SchurColoring 545 w) : w r.1 ≠ w (546 - r.1) := by
  have hm : (546 - r.1, 546 - r.1) ∈ legs r := by simp [legs]
  have hb := legs_wrap r h.1 _ hm
  have he := (h.2 _ hm).2
  dsimp only at hb he
  have ht : r.1 + ((546 - r.1 + (546 - r.1)) % 546) = 546 - r.1 := by omega
  intro hs
  apply hw r.1 ((546 - r.1 + (546 - r.1)) % 546) (by omega) (by omega) (by omega)
    (hs.trans he)
  rw [ht, hs]

end ModularRoutes

/-- Every proper colouring in the 23 patterns, allowing colour renaming,
has exactly one of the direct or indirect routes. -/
theorem InPatterns.unique_modular_route {w : Nat → Fin 6} (h : InPatterns w)
    (hw : SchurColoring 545 w) : ∃! r, ModularRoutes.Occurs w r := by
  obtain ⟨K, hK, π, hp⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hK
  have hp' : Completes cores[i]! (π ∘ w) := by simpa [hi] using hp
  have hw' : SchurColoring 545 (π ∘ w) := by
    intro x y hx hy hxy he hz
    exact hw _ _ hx hy hxy (π.injective he) (π.injective hz)
  obtain ⟨r, _, hr, hu⟩ := ModularRoutes.classify hw' hi hp'
  exact ⟨r, (ModularRoutes.occurs_rename π w r).mp hr,
    fun s hs => hu s ((ModularRoutes.occurs_rename π w s).mpr hs)⟩

end ClassicalSchur.Locked545
