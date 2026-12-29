/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.Sweep

namespace OddAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def Ready (L : List (List ℕ)) (d hi : ℕ) (a : List ℕ) : Prop :=
  ∃ t, sweep L d hi a t = true

def Higher (a b : List ℕ) : Prop := ∃ t, above a b t = true

theorem fuse (a : List ℕ) (x y : ℕ) (r : List ℕ)
    (h0 : Higher ((x+13*0) :: a) (y :: r))
    (h1 : Higher ((x+13*1) :: a) (y :: r))
    (h2 : Higher ((x+13*2) :: a) (y :: r)) :
    Higher a (x :: y :: r) := by
  obtain ⟨d0, e0⟩ := h0
  obtain ⟨d1, e1⟩ := h1
  obtain ⟨d2, e2⟩ := h2
  refine ⟨.node [d0, d1, d2], ?_⟩
  change (above ((x+13*0) :: a) (y :: r) d0 &&
    (above ((x+13*1) :: a) (y :: r) d1 &&
    (above ((x+13*2) :: a) (y :: r) d2 && true))) = true
  rw [e0, e1, e2]
  rfl

theorem merge1 (L : List (List ℕ)) (d : ℕ) (a : List ℕ)
    (h0 : Ready L d 1 (0 :: a)) :
    Ready L (d+1) 1 a := by
  obtain ⟨t0, e0⟩ := h0
  refine ⟨.node [t0], ?_⟩
  change (sweep L d 1 (0 :: a) t0 && true) = true
  rw [e0]
  rfl

theorem merge2 (L : List (List ℕ)) (d : ℕ) (a : List ℕ)
    (h0 : Ready L d 1 (0 :: a))
    (h1 : Ready L d 2 (1 :: a)) :
    Ready L (d+1) 2 a := by
  obtain ⟨t0, e0⟩ := h0
  obtain ⟨t1, e1⟩ := h1
  refine ⟨.node [t0, t1], ?_⟩
  change (sweep L d 1 (0 :: a) t0 && (sweep L d 2 (1 :: a) t1 && true)) = true
  rw [e0, e1]
  rfl

theorem merge3 (L : List (List ℕ)) (d : ℕ) (a : List ℕ)
    (h0 : Ready L d 1 (0 :: a))
    (h1 : Ready L d 2 (1 :: a))
    (h2 : Ready L d 3 (2 :: a)) :
    Ready L (d+1) 3 a := by
  obtain ⟨t0, e0⟩ := h0
  obtain ⟨t1, e1⟩ := h1
  obtain ⟨t2, e2⟩ := h2
  refine ⟨.node [t0, t1, t2], ?_⟩
  change (sweep L d 1 (0 :: a) t0 && (sweep L d 2 (1 :: a) t1 && (sweep L d 3 (2 :: a) t2 && true))) = true
  rw [e0, e1, e2]
  rfl

theorem merge4 (L : List (List ℕ)) (d : ℕ) (a : List ℕ)
    (h0 : Ready L d 1 (0 :: a))
    (h1 : Ready L d 2 (1 :: a))
    (h2 : Ready L d 3 (2 :: a))
    (h3 : Ready L d 4 (3 :: a)) :
    Ready L (d+1) 4 a := by
  obtain ⟨t0, e0⟩ := h0
  obtain ⟨t1, e1⟩ := h1
  obtain ⟨t2, e2⟩ := h2
  obtain ⟨t3, e3⟩ := h3
  refine ⟨.node [t0, t1, t2, t3], ?_⟩
  change (sweep L d 1 (0 :: a) t0 && (sweep L d 2 (1 :: a) t1 && (sweep L d 3 (2 :: a) t2 && (sweep L d 4 (3 :: a) t3 && true)))) = true
  rw [e0, e1, e2, e3]
  rfl

theorem merge5 (L : List (List ℕ)) (d : ℕ) (a : List ℕ)
    (h0 : Ready L d 1 (0 :: a))
    (h1 : Ready L d 2 (1 :: a))
    (h2 : Ready L d 3 (2 :: a))
    (h3 : Ready L d 4 (3 :: a))
    (h4 : Ready L d 5 (4 :: a)) :
    Ready L (d+1) 5 a := by
  obtain ⟨t0, e0⟩ := h0
  obtain ⟨t1, e1⟩ := h1
  obtain ⟨t2, e2⟩ := h2
  obtain ⟨t3, e3⟩ := h3
  obtain ⟨t4, e4⟩ := h4
  refine ⟨.node [t0, t1, t2, t3, t4], ?_⟩
  change (sweep L d 1 (0 :: a) t0 && (sweep L d 2 (1 :: a) t1 && (sweep L d 3 (2 :: a) t2 && (sweep L d 4 (3 :: a) t3 && (sweep L d 5 (4 :: a) t4 && true))))) = true
  rw [e0, e1, e2, e3, e4]
  rfl

theorem merge6 (L : List (List ℕ)) (d : ℕ) (a : List ℕ)
    (h0 : Ready L d 1 (0 :: a))
    (h1 : Ready L d 2 (1 :: a))
    (h2 : Ready L d 3 (2 :: a))
    (h3 : Ready L d 4 (3 :: a))
    (h4 : Ready L d 5 (4 :: a))
    (h5 : Ready L d 6 (5 :: a)) :
    Ready L (d+1) 6 a := by
  obtain ⟨t0, e0⟩ := h0
  obtain ⟨t1, e1⟩ := h1
  obtain ⟨t2, e2⟩ := h2
  obtain ⟨t3, e3⟩ := h3
  obtain ⟨t4, e4⟩ := h4
  obtain ⟨t5, e5⟩ := h5
  refine ⟨.node [t0, t1, t2, t3, t4, t5], ?_⟩
  change (sweep L d 1 (0 :: a) t0 && (sweep L d 2 (1 :: a) t1 && (sweep L d 3 (2 :: a) t2 && (sweep L d 4 (3 :: a) t3 && (sweep L d 5 (4 :: a) t4 && (sweep L d 6 (5 :: a) t5 && true)))))) = true
  rw [e0, e1, e2, e3, e4, e5]
  rfl

theorem merge7 (L : List (List ℕ)) (d : ℕ) (a : List ℕ)
    (h0 : Ready L d 1 (0 :: a))
    (h1 : Ready L d 2 (1 :: a))
    (h2 : Ready L d 3 (2 :: a))
    (h3 : Ready L d 4 (3 :: a))
    (h4 : Ready L d 5 (4 :: a))
    (h5 : Ready L d 6 (5 :: a))
    (h6 : Ready L d 7 (6 :: a)) :
    Ready L (d+1) 7 a := by
  obtain ⟨t0, e0⟩ := h0
  obtain ⟨t1, e1⟩ := h1
  obtain ⟨t2, e2⟩ := h2
  obtain ⟨t3, e3⟩ := h3
  obtain ⟨t4, e4⟩ := h4
  obtain ⟨t5, e5⟩ := h5
  obtain ⟨t6, e6⟩ := h6
  refine ⟨.node [t0, t1, t2, t3, t4, t5, t6], ?_⟩
  change (sweep L d 1 (0 :: a) t0 && (sweep L d 2 (1 :: a) t1 && (sweep L d 3 (2 :: a) t2 && (sweep L d 4 (3 :: a) t3 && (sweep L d 5 (4 :: a) t4 && (sweep L d 6 (5 :: a) t5 && (sweep L d 7 (6 :: a) t6 && true))))))) = true
  rw [e0, e1, e2, e3, e4, e5, e6]
  rfl

theorem merge8 (L : List (List ℕ)) (d : ℕ) (a : List ℕ)
    (h0 : Ready L d 1 (0 :: a))
    (h1 : Ready L d 2 (1 :: a))
    (h2 : Ready L d 3 (2 :: a))
    (h3 : Ready L d 4 (3 :: a))
    (h4 : Ready L d 5 (4 :: a))
    (h5 : Ready L d 6 (5 :: a))
    (h6 : Ready L d 7 (6 :: a))
    (h7 : Ready L d 8 (7 :: a)) :
    Ready L (d+1) 8 a := by
  obtain ⟨t0, e0⟩ := h0
  obtain ⟨t1, e1⟩ := h1
  obtain ⟨t2, e2⟩ := h2
  obtain ⟨t3, e3⟩ := h3
  obtain ⟨t4, e4⟩ := h4
  obtain ⟨t5, e5⟩ := h5
  obtain ⟨t6, e6⟩ := h6
  obtain ⟨t7, e7⟩ := h7
  refine ⟨.node [t0, t1, t2, t3, t4, t5, t6, t7], ?_⟩
  change (sweep L d 1 (0 :: a) t0 && (sweep L d 2 (1 :: a) t1 && (sweep L d 3 (2 :: a) t2 && (sweep L d 4 (3 :: a) t3 && (sweep L d 5 (4 :: a) t4 && (sweep L d 6 (5 :: a) t5 && (sweep L d 7 (6 :: a) t6 && (sweep L d 8 (7 :: a) t7 && true)))))))) = true
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  rfl

theorem merge9 (L : List (List ℕ)) (d : ℕ) (a : List ℕ)
    (h0 : Ready L d 1 (0 :: a))
    (h1 : Ready L d 2 (1 :: a))
    (h2 : Ready L d 3 (2 :: a))
    (h3 : Ready L d 4 (3 :: a))
    (h4 : Ready L d 5 (4 :: a))
    (h5 : Ready L d 6 (5 :: a))
    (h6 : Ready L d 7 (6 :: a))
    (h7 : Ready L d 8 (7 :: a))
    (h8 : Ready L d 9 (8 :: a)) :
    Ready L (d+1) 9 a := by
  obtain ⟨t0, e0⟩ := h0
  obtain ⟨t1, e1⟩ := h1
  obtain ⟨t2, e2⟩ := h2
  obtain ⟨t3, e3⟩ := h3
  obtain ⟨t4, e4⟩ := h4
  obtain ⟨t5, e5⟩ := h5
  obtain ⟨t6, e6⟩ := h6
  obtain ⟨t7, e7⟩ := h7
  obtain ⟨t8, e8⟩ := h8
  refine ⟨.node [t0, t1, t2, t3, t4, t5, t6, t7, t8], ?_⟩
  change (sweep L d 1 (0 :: a) t0 && (sweep L d 2 (1 :: a) t1 && (sweep L d 3 (2 :: a) t2 && (sweep L d 4 (3 :: a) t3 && (sweep L d 5 (4 :: a) t4 && (sweep L d 6 (5 :: a) t5 && (sweep L d 7 (6 :: a) t6 && (sweep L d 8 (7 :: a) t7 && (sweep L d 9 (8 :: a) t8 && true))))))))) = true
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]
  rfl

theorem merge10 (L : List (List ℕ)) (d : ℕ) (a : List ℕ)
    (h0 : Ready L d 1 (0 :: a))
    (h1 : Ready L d 2 (1 :: a))
    (h2 : Ready L d 3 (2 :: a))
    (h3 : Ready L d 4 (3 :: a))
    (h4 : Ready L d 5 (4 :: a))
    (h5 : Ready L d 6 (5 :: a))
    (h6 : Ready L d 7 (6 :: a))
    (h7 : Ready L d 8 (7 :: a))
    (h8 : Ready L d 9 (8 :: a))
    (h9 : Ready L d 10 (9 :: a)) :
    Ready L (d+1) 10 a := by
  obtain ⟨t0, e0⟩ := h0
  obtain ⟨t1, e1⟩ := h1
  obtain ⟨t2, e2⟩ := h2
  obtain ⟨t3, e3⟩ := h3
  obtain ⟨t4, e4⟩ := h4
  obtain ⟨t5, e5⟩ := h5
  obtain ⟨t6, e6⟩ := h6
  obtain ⟨t7, e7⟩ := h7
  obtain ⟨t8, e8⟩ := h8
  obtain ⟨t9, e9⟩ := h9
  refine ⟨.node [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9], ?_⟩
  change (sweep L d 1 (0 :: a) t0 && (sweep L d 2 (1 :: a) t1 && (sweep L d 3 (2 :: a) t2 && (sweep L d 4 (3 :: a) t3 && (sweep L d 5 (4 :: a) t4 && (sweep L d 6 (5 :: a) t5 && (sweep L d 7 (6 :: a) t6 && (sweep L d 8 (7 :: a) t7 && (sweep L d 9 (8 :: a) t8 && (sweep L d 10 (9 :: a) t9 && true)))))))))) = true
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  rfl

theorem merge11 (L : List (List ℕ)) (d : ℕ) (a : List ℕ)
    (h0 : Ready L d 1 (0 :: a))
    (h1 : Ready L d 2 (1 :: a))
    (h2 : Ready L d 3 (2 :: a))
    (h3 : Ready L d 4 (3 :: a))
    (h4 : Ready L d 5 (4 :: a))
    (h5 : Ready L d 6 (5 :: a))
    (h6 : Ready L d 7 (6 :: a))
    (h7 : Ready L d 8 (7 :: a))
    (h8 : Ready L d 9 (8 :: a))
    (h9 : Ready L d 10 (9 :: a))
    (h10 : Ready L d 11 (10 :: a)) :
    Ready L (d+1) 11 a := by
  obtain ⟨t0, e0⟩ := h0
  obtain ⟨t1, e1⟩ := h1
  obtain ⟨t2, e2⟩ := h2
  obtain ⟨t3, e3⟩ := h3
  obtain ⟨t4, e4⟩ := h4
  obtain ⟨t5, e5⟩ := h5
  obtain ⟨t6, e6⟩ := h6
  obtain ⟨t7, e7⟩ := h7
  obtain ⟨t8, e8⟩ := h8
  obtain ⟨t9, e9⟩ := h9
  obtain ⟨t10, e10⟩ := h10
  refine ⟨.node [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10], ?_⟩
  change (sweep L d 1 (0 :: a) t0 && (sweep L d 2 (1 :: a) t1 && (sweep L d 3 (2 :: a) t2 && (sweep L d 4 (3 :: a) t3 && (sweep L d 5 (4 :: a) t4 && (sweep L d 6 (5 :: a) t5 && (sweep L d 7 (6 :: a) t6 && (sweep L d 8 (7 :: a) t7 && (sweep L d 9 (8 :: a) t8 && (sweep L d 10 (9 :: a) t9 && (sweep L d 11 (10 :: a) t10 && true))))))))))) = true
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  rfl

theorem merge12 (L : List (List ℕ)) (d : ℕ) (a : List ℕ)
    (h0 : Ready L d 1 (0 :: a))
    (h1 : Ready L d 2 (1 :: a))
    (h2 : Ready L d 3 (2 :: a))
    (h3 : Ready L d 4 (3 :: a))
    (h4 : Ready L d 5 (4 :: a))
    (h5 : Ready L d 6 (5 :: a))
    (h6 : Ready L d 7 (6 :: a))
    (h7 : Ready L d 8 (7 :: a))
    (h8 : Ready L d 9 (8 :: a))
    (h9 : Ready L d 10 (9 :: a))
    (h10 : Ready L d 11 (10 :: a))
    (h11 : Ready L d 12 (11 :: a)) :
    Ready L (d+1) 12 a := by
  obtain ⟨t0, e0⟩ := h0
  obtain ⟨t1, e1⟩ := h1
  obtain ⟨t2, e2⟩ := h2
  obtain ⟨t3, e3⟩ := h3
  obtain ⟨t4, e4⟩ := h4
  obtain ⟨t5, e5⟩ := h5
  obtain ⟨t6, e6⟩ := h6
  obtain ⟨t7, e7⟩ := h7
  obtain ⟨t8, e8⟩ := h8
  obtain ⟨t9, e9⟩ := h9
  obtain ⟨t10, e10⟩ := h10
  obtain ⟨t11, e11⟩ := h11
  refine ⟨.node [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11], ?_⟩
  change (sweep L d 1 (0 :: a) t0 && (sweep L d 2 (1 :: a) t1 && (sweep L d 3 (2 :: a) t2 && (sweep L d 4 (3 :: a) t3 && (sweep L d 5 (4 :: a) t4 && (sweep L d 6 (5 :: a) t5 && (sweep L d 7 (6 :: a) t6 && (sweep L d 8 (7 :: a) t7 && (sweep L d 9 (8 :: a) t8 && (sweep L d 10 (9 :: a) t9 && (sweep L d 11 (10 :: a) t10 && (sweep L d 12 (11 :: a) t11 && true)))))))))))) = true
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  rfl

theorem merge13 (L : List (List ℕ)) (d : ℕ) (a : List ℕ)
    (h0 : Ready L d 1 (0 :: a))
    (h1 : Ready L d 2 (1 :: a))
    (h2 : Ready L d 3 (2 :: a))
    (h3 : Ready L d 4 (3 :: a))
    (h4 : Ready L d 5 (4 :: a))
    (h5 : Ready L d 6 (5 :: a))
    (h6 : Ready L d 7 (6 :: a))
    (h7 : Ready L d 8 (7 :: a))
    (h8 : Ready L d 9 (8 :: a))
    (h9 : Ready L d 10 (9 :: a))
    (h10 : Ready L d 11 (10 :: a))
    (h11 : Ready L d 12 (11 :: a))
    (h12 : Ready L d 13 (12 :: a)) :
    Ready L (d+1) 13 a := by
  obtain ⟨t0, e0⟩ := h0
  obtain ⟨t1, e1⟩ := h1
  obtain ⟨t2, e2⟩ := h2
  obtain ⟨t3, e3⟩ := h3
  obtain ⟨t4, e4⟩ := h4
  obtain ⟨t5, e5⟩ := h5
  obtain ⟨t6, e6⟩ := h6
  obtain ⟨t7, e7⟩ := h7
  obtain ⟨t8, e8⟩ := h8
  obtain ⟨t9, e9⟩ := h9
  obtain ⟨t10, e10⟩ := h10
  obtain ⟨t11, e11⟩ := h11
  obtain ⟨t12, e12⟩ := h12
  refine ⟨.node [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12], ?_⟩
  change (sweep L d 1 (0 :: a) t0 && (sweep L d 2 (1 :: a) t1 && (sweep L d 3 (2 :: a) t2 && (sweep L d 4 (3 :: a) t3 && (sweep L d 5 (4 :: a) t4 && (sweep L d 6 (5 :: a) t5 && (sweep L d 7 (6 :: a) t6 && (sweep L d 8 (7 :: a) t7 && (sweep L d 9 (8 :: a) t8 && (sweep L d 10 (9 :: a) t9 && (sweep L d 11 (10 :: a) t10 && (sweep L d 12 (11 :: a) t11 && (sweep L d 13 (12 :: a) t12 && true))))))))))))) = true
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  rfl

end OddAudit
