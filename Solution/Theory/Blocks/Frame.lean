/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/
module

public import Solution.Theory.CycleCode

/-!
# Exterior blocks for 1020 and 1041

Fix two distinct points in the same block. Each exterior point has a profile,
the two colours seen from those points, encoded in base three. The three colours
in order are the symmetric atom other than the block colour, the arrow and its
converse. We use only the points outside the fixed block.
-/

@[expose] public section

namespace RACatalog.S2N1.Blocks.Many

abbrev Hue := Fin 3
abbrev Profile := Fin 9

abbrev Table := Hue → Hue → Hue → Bool

/-- The restriction of the cycle table of 1041 to edges between blocks. -/
def ok (a b c : Hue) : Bool :=
  (0x5dfbafe : ℕ).testBit (9 * a.val + 3 * b.val + c.val)

def coord (p : Profile) (d : Fin 2) : Hue :=
  if d = 0 then ⟨p.val / 3, by omega⟩ else ⟨p.val % 3, by omega⟩

def link (F : Table) (p q : Profile) (h : Hue) : Bool :=
  F (coord p 0) h (coord q 0) && F (coord p 1) h (coord q 1)

/-- The part of the representation seen from the fixed pair.
The type of points and the type of exterior blocks can both be infinite. -/
structure Frame (X B : Type) (F : Table := ok) where
  block : X → B
  profile : X → Profile
  edge : X → X → Hue
  reverse : ∀ x y, block x ≠ block y → edge y x = -edge x y
  legal : ∀ x y, block x ≠ block y → link F (profile x) (profile y) (edge x y)
  triangle : ∀ x y z, block x ≠ block y → block x ≠ block z → block y ≠ block z →
    F (edge x y) (edge y z) (edge x z)
  allProfiles : ∀ p, ∃ x, profile x = p
  allColours : ∀ i d a, ∃ x, block x = i ∧ coord (profile x) d = a
  across : ∀ x j h, block x ≠ j → ∃ y, block y = j ∧ edge x y = h
  witness : ∀ x d h a, F (coord (profile x) d) h a →
    ∃ y, block x ≠ block y ∧ edge x y = h ∧ coord (profile y) d = a

variable {X B : Type} {F : Table} (M : Frame X B F)

/-- A profile occurs in a block. -/
structure V (i : B) (p : Profile) : Prop where
  exists_point : ∃ x, M.block x = i ∧ M.profile x = p

/-- A colour occurs between profiles in two blocks. -/
structure E (i j : B) (p q : Profile) (h : Hue) : Prop where
  exists_edge : ∃ x y, M.block x = i ∧ M.block y = j ∧
    M.profile x = p ∧ M.profile y = q ∧ M.edge x y = h

/-- A disjunction presented as a clause, ready for resolution. -/
def Alts {α : Type} (s : List α) (P : α → Prop) (tail : Prop := False) : Prop :=
  s.foldr (fun x t => (¬ P x) → t) tail

theorem offer {α : Type} {s : List α} {P : α → Prop} {tail : Prop} {x : α}
    (mem : x ∈ s) (h : P x) : Alts s P tail := by
  induction s with
  | nil => simp at mem
  | cons y s ih =>
    intro no
    rcases List.mem_cons.mp mem with rfl | m
    · exact (no h).elim
    · exact ih m

theorem skip {α : Type} (s : List α) (P : α → Prop) {t : Prop}
    (h : t) : Alts s P t := by
  induction s with
  | nil => exact h
  | cons _ _ ih => exact fun _ => ih

theorem positive {P : Prop} (p : P) : (¬ P) → False := fun n => n p

variable {i j k : B}

theorem left (i j : B) (p q : Profile) (h : Hue) :
    E M i j p q h → (¬ V M i p) → False := by
  rintro ⟨x, y, hx, _, px, _⟩ n
  exact n ⟨x, hx, px⟩

theorem flip (ij : i ≠ j) (p q : Profile) (h : Hue) :
    E M i j p q h → (¬ E M j i q p (-h)) → False := by
  rintro ⟨x, y, hx, hy, px, py, c⟩ n
  exact n ⟨y, x, hy, hx, py, px, by rw [M.reverse x y (by rwa [hx, hy]), c]⟩

theorem cover (p : Profile) : ∃ i, V M i p := by
  obtain ⟨x, h⟩ := M.allProfiles p
  exact ⟨_, x, rfl, h⟩

theorem onto (i : B) (d : Fin 2) (a : Hue) :
    Alts ((List.finRange 9).filter fun p => coord p d == a) (V M i) := by
  obtain ⟨x, hx, c⟩ := M.allColours i d a
  exact offer (x := M.profile x) (by simp [c]) ⟨x, hx, rfl⟩

theorem join (ij : i ≠ j) (p q : Profile) :
    V M i p → V M j q →
    Alts ((List.finRange 3).filter (link F p q)) (E M i j p q) := by
  rintro ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  have t := M.legal x y (by rwa [hx, hy])
  exact offer (x := M.edge x y) (by simp [t]) ⟨x, y, hx, hy, rfl, rfl, rfl⟩

theorem see (ij : i ≠ j) (p : Profile) (h : Hue) :
    V M i p → Alts ((List.finRange 9).filter fun q => link F p q h)
      (fun q => E M i j p q h) := by
  rintro ⟨x, hx, rfl⟩
  obtain ⟨y, hy, c⟩ := M.across x j h (by rwa [hx])
  have t := M.legal x y (by rwa [hx, hy])
  rw [c] at t
  exact offer (x := M.profile y) (by simp [t]) ⟨x, y, hx, hy, rfl, rfl, c⟩

theorem need (d : Fin 2) (h a : Hue) (p : Profile) (valid : F (coord p d) h a)
    (v : V M i p) : ∃ j, i ≠ j ∧
      Alts ((List.finRange 9).filter fun q => link F p q h && coord q d == a)
        (fun q => E M i j p q h) := by
  obtain ⟨x, hx, rfl⟩ := v.exists_point
  obtain ⟨y, xy, c, t⟩ := M.witness x d h a valid
  have l := M.legal x y xy
  rw [c] at l
  exact ⟨M.block y, hx ▸ xy, offer (x := M.profile y) (by simp [t, l])
    ⟨x, y, hx, rfl, rfl, rfl, c⟩⟩

def hits (F : Table) (p q w : Profile) (h : Hue) (a b : ℕ) : Bool :=
  (List.finRange 3).all fun u => (List.finRange 3).all fun v =>
    !(link F p w u && link F q w v && F h v u) || a.testBit u || b.testBit v

/-- Fix an edge and a point in a third block. The two new colours must
meet any cover of the set of compatible pairs of colours. -/
theorem tip (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (p q w : Profile) (h : Hue) (a b : ℕ) (valid : hits F p q w h a b) :
    E M i j p q h → V M k w →
      Alts ((List.finRange 3).filter fun (u : Hue) => a.testBit u.val) (E M i k p w)
        (Alts ((List.finRange 3).filter fun (v : Hue) => b.testBit v.val) (E M j k q w)) := by
  rintro ⟨x, y, hx, hy, rfl, rfl, rfl⟩ ⟨z, hz, rfl⟩
  have xz : M.block x ≠ M.block z := by rwa [hx, hz]
  have yz : M.block y ≠ M.block z := by rwa [hy, hz]
  have t := M.triangle x y z (by rwa [hx, hy]) xz yz
  have f := List.all_eq_true.mp (List.all_eq_true.mp valid (M.edge x z) (by simp))
    (M.edge y z) (by simp)
  simp only [M.legal x z xz, M.legal y z yz, t, Bool.and_self, Bool.not_true,
    Bool.false_or, Bool.or_eq_true] at f
  rcases f with u | v
  · exact offer (x := M.edge x z) (by simp [u]) ⟨x, z, hx, hz, rfl, rfl, rfl⟩
  · exact skip _ _ (offer (x := M.edge y z) (by simp [v]) ⟨y, z, hy, hz, rfl, rfl, rfl⟩)

end RACatalog.S2N1.Blocks.Many
