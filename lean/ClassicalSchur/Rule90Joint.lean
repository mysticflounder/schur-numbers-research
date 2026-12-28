/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90Near

/-! Joint extension at 8 and 16 on the common Rule 90 domain.
See `research/rule90-546/joint.md`. -/

namespace ClassicalSchur.Rule90.Joint

def E : Finset ℕ := (D.erase 8).erase 16

theorem mem_E {x : ℕ} : x ∈ E ↔ x ≠ 16 ∧ x ≠ 8 ∧ x ∈ D := by
  simp only [E, Finset.mem_erase]

theorem card_E : E.card = 373 := by
  have h8 : 8 ∈ D := (mem_D _).2 (by decide)
  have h16 : 16 ∈ D.erase 8 := Finset.mem_erase.mpr ⟨by decide, (mem_D _).2 (by decide)⟩
  rw [E, Finset.card_erase_of_mem h16, card_D_erase h8]

/-- The first clause handles the repeated summand i + i. -/
def Blocked (c : ℕ → Fin 5) (i : ℕ) (a : Fin 5) : Prop :=
  (i+i ∈ E ∧ c (i+i) = a) ∨
  ∃ x ∈ E, ∃ y ∈ E, c x = a ∧ c y = a ∧ (x+y = i ∨ i+x = y)

def Available (c : ℕ → Fin 5) (i : ℕ) (a : Fin 5) : Prop := ¬ Blocked c i a

def fill (c : ℕ → Fin 5) (a b : Fin 5) (x : ℕ) : Fin 5 :=
  if x = 8 then a else if x = 16 then b else c x

private theorem fill_on {x : ℕ} (hx : x ∈ E) (c : ℕ → Fin 5) (a b : Fin 5) :
    fill c a b x = c x := by
  obtain ⟨h,k,_⟩ := mem_E.mp hx
  simp [fill, h, k]

private theorem legal {c : ℕ → Fin 5} (h : Proper D c) {i : ℕ} (hi : i ∈ D) :
    Available c i (c i) := by
  rintro (⟨hd,he⟩ | ⟨x,hx,y,hy,h1,h2,he | he⟩)
  · exact h i hi i hi (mem_E.mp hd).2.2 rfl he.symm
  · subst i
    exact h x (mem_E.mp hx).2.2 y (mem_E.mp hy).2.2 hi (h1.trans h2.symm) h1
  · subst y
    exact h i hi x (mem_E.mp hx).2.2 (mem_E.mp hy).2.2 h1.symm h2.symm

private theorem insert_one {c : ℕ → Fin 5} {i : ℕ} (hi : 0 < i) (h : Proper E c)
    (ha : Available c i (c i)) : Proper (insert i E) c := by
  intro x hx y hy hz he hf
  rw [Finset.mem_insert] at hx hy hz
  rcases hx with hx | hx
  · subst x
    rcases hy with hy | hy
    · subst y
      exact ha (.inl ⟨hz.resolve_left (by omega), hf.symm⟩)
    · exact ha (.inr ⟨y,hy,i+y,hz.resolve_left (by have := (mem_D _).mp (mem_E.mp hy).2.2; omega),
        he.symm,hf.symm,.inr rfl⟩)
  · rcases hy with hy | hy
    · subst y
      exact ha (.inr ⟨x,hx,x+i,hz.resolve_left (by have := (mem_D _).mp (mem_E.mp hx).2.2; omega),
        he,hf.symm.trans he,.inr (Nat.add_comm _ _)⟩)
    · rcases hz with rfl | hz
      · exact ha (.inr ⟨x,hx,y,hy,hf,he.symm.trans hf,.inl rfl⟩)
      · exact h x hx y hy hz he hf

private theorem joint {c : ℕ → Fin 5} :
    Proper D c ↔ Proper E c ∧ Available c 8 (c 8) ∧ Available c 16 (c 16) ∧ c 8 ≠ c 16 := by
  have h8 : 8 ∈ D := (mem_D _).2 (by decide)
  have h16 : 16 ∈ D := (mem_D _).2 (by decide)
  constructor
  · intro h
    exact ⟨fun x hx y hy hz => h x (mem_E.mp hx).2.2 y (mem_E.mp hy).2.2 (mem_E.mp hz).2.2,
      legal h h8, legal h h16, h 8 h8 8 h8 h16 rfl⟩
  · rintro ⟨h,ha,hb,hab⟩ x hx y hy hz he hf
    have keep (i j : ℕ) (p : (i = 8 ∧ j = 16) ∨ (i = 16 ∧ j = 8)) (hj : c x ≠ c j)
        (z : ℕ) (hzd : z ∈ D) (e : c x = c z) : z ∈ insert i E := by
      have nej : z ≠ j := fun eq => hj (e.trans (congrArg c eq))
      rw [Finset.mem_insert, mem_E]
      rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
    by_cases hxa : c x = c 8
    · have g := keep 8 16 (.inl ⟨rfl,rfl⟩) (fun eq => hab (hxa.symm.trans eq))
      exact insert_one (by decide) h ha x (g x hx rfl) y (g y hy he) (g _ hz hf) he hf
    · have g := keep 16 8 (.inr ⟨rfl,rfl⟩) hxa
      exact insert_one (by decide) h hb x (g x hx rfl) y (g y hy he) (g _ hz hf) he hf

private theorem avail_fill (c : ℕ → Fin 5) (a b : Fin 5) (i : ℕ) (j : Fin 5) :
    Available (fill c a b) i j ↔ Available c i j := by
  unfold Available Blocked
  apply not_congr
  constructor <;> rintro (⟨hx,h⟩ | ⟨x,hx,y,hy,e,f,h⟩)
  · exact .inl ⟨hx, (fill_on hx c a b).symm.trans h⟩
  · exact .inr ⟨x,hx,y,hy,(fill_on hx c a b).symm.trans e,(fill_on hy c a b).symm.trans f,h⟩
  · exact .inl ⟨hx, (fill_on hx c a b).trans h⟩
  · exact .inr ⟨x,hx,y,hy,(fill_on hx c a b).trans e,(fill_on hy c a b).trans f,h⟩

/-- All mixed constraints reduce to a single disequality, forced by 8 + 8 = 16. -/
theorem extension (c : ℕ → Fin 5) (a b : Fin 5) :
    Proper D (fill c a b) ↔ Proper E c ∧ Available c 8 a ∧ Available c 16 b ∧ a ≠ b := by
  have hp : Proper E (fill c a b) ↔ Proper E c := by
    unfold Proper
    constructor <;> intro h x hx y hy hz <;> specialize h x hx y hy hz <;>
      simpa only [fill_on hx, fill_on hy, fill_on hz] using h
  rw [joint, hp, show fill c a b 8 = a by simp [fill], show fill c a b 16 = b by simp [fill],
    avail_fill, avail_fill]

theorem colourable :
    (∃ c, Proper D c) ↔ ∃ c, Proper E c ∧ ∃ a b, Available c 8 a ∧ Available c 16 b ∧ a ≠ b := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨h,g⟩ := joint.mp hc
    exact ⟨c,h,c 8,c 16,g⟩
  · rintro ⟨c,h,a,b,g⟩
    exact ⟨_, (extension c a b).mpr ⟨h,g⟩⟩

/-- When neither site is blocked outright, failure means a shared singleton. -/
theorem no_extension {c : ℕ → Fin 5} (hc : Proper E c) :
    (¬ ∃ a b, Proper D (fill c a b)) ↔
    (∀ a, Blocked c 8 a) ∨ (∀ b, Blocked c 16 b) ∨
    ∃ k, (∀ a, Available c 8 a ↔ a = k) ∧ (∀ b, Available c 16 b ↔ b = k) := by
  classical
  constructor
  · intro h
    by_cases ha : ∃ a, Available c 8 a
    · by_cases hb : ∃ b, Available c 16 b
      · obtain ⟨a,ha⟩ := ha
        obtain ⟨b,hb⟩ := hb
        have same {i j} (hi : Available c 8 i) (hj : Available c 16 j) : i = j := by
          by_contra hne
          exact h ⟨i,j,(extension _ _ _).mpr ⟨hc,hi,hj,hne⟩⟩
        obtain rfl := same ha hb
        exact .inr (.inr ⟨a, fun i => ⟨fun hi => same hi hb, fun e => e.symm ▸ ha⟩,
          fun j => ⟨fun hj => (same ha hj).symm, fun e => e.symm ▸ hb⟩⟩)
      · exact .inr (.inl fun b => Classical.byContradiction fun h' => hb ⟨b,h'⟩)
    · exact .inl fun a => Classical.byContradiction fun h' => ha ⟨a,h'⟩
  · rintro h ⟨a,b,hp⟩
    obtain ⟨_,ha,hb,hne⟩ := (extension _ _ _).mp hp
    rcases h with h | h | ⟨k,u,v⟩
    · exact ha (h a)
    · exact hb (h b)
    · exact hne (((u a).mp ha).trans ((v b).mp hb).symm)

end ClassicalSchur.Rule90.Joint
