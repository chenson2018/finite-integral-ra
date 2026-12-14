/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/
module
public import Solution.Theory.RA1300.Diamond
public import Solution.Theory.RA1300.Geometry
public import Solution.Theory.CycleCode
public import Catalog.Atoms5.S2N1.RA1300

@[expose] public section
namespace RACatalog.S2N1.RA1300
open Network
open Cslib.RelationAlgebra IntegralAtom

def C : CycleCode := (⟨_, cycleCodeSound _⟩ : (c : CycleCode) × c.Sound ra1300).1
def sound : C.Sound ra1300 := (⟨_, cycleCodeSound _⟩ : (c : CycleCode) × c.Sound ra1300).2

variable {X : Type}

def asTable (M : C.Rep X) : Table X where
  L x y := ⟨M.L x y, M.lt x y⟩
  turn x y := by
    apply Fin.ext
    exact (M.L_conv sound.lawful x y).trans
      ((by decide +kernel : ∀ i : Label, C.conv i.val = (converse i).val)
        ⟨M.L x y,M.lt x y⟩)
  triangle x y z := by
    exact (by decide +kernel : ∀ h a b : Label, C.cyc h.val b.val a.val → Legal h a b)
      ⟨M.L x y,_⟩ ⟨M.L x z,_⟩ ⟨M.L y z,_⟩ (M.cyc x z y)
  witness x y a b h := by
    have t : C.cyc a.val (C.conv b.val) (M.L x y) :=
      (by decide +kernel : ∀ i j k : Label, Legal i j k → C.cyc j.val (C.conv k.val) i.val)
        ⟨M.L x y, M.lt x y⟩ a b h
    obtain ⟨z,p,q⟩ := M.wit x y _ _ a.isLt (sound.lawful.conv_lt b.isLt) t
    exact ⟨z,Fin.ext p,Fin.ext ((M.L_conv sound.lawful z y).trans
      (q ▸ sound.lawful.conv_conv b.isLt))⟩

namespace Table
variable (M : Table X) {x y z w : X}

theorem sym (h : M.L x y = 1) : M.L y x = 1 := by rw [M.turn x y,h]; rfl

theorem arrow (h : M.L x y = 4) : M.L y x = 3 := by rw [M.turn x y,h]; rfl

theorem adjacent (h : M.L x y = 1) : M.Has x y 2 := by unfold Network.Table.Has; rw [h]; rfl

theorem directed (h : M.L x y = 3) : M.Has x y 8 := by unfold Network.Table.Has; rw [h]; rfl

theorem only (zero : ∀ x y, M.L x y = 0 ↔ x = y)
    (sq : M.Excluded 8) (di : M.Excluded 2) (h : M.L x y = 3)
    (p : M.L x z = 1) (q : M.L y z = 1) (r : M.L x w = 1) (s : M.L y w = 1) : z = w := by
  have t := M.triangle x z w
  rw [p,r] at t
  rcases (by decide +kernel : ∀ i : Label, Legal 1 1 i → i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4)
      _ t with e|e|e|e
  · exact (zero z w).mp e
  · exact (di x y z w (M.directed h) (M.adjacent p) (M.adjacent q)
      (M.adjacent r) (M.adjacent s) (M.adjacent e)).elim
  · exact (sq x y z w (M.directed h) (M.adjacent p) (M.adjacent q)
      (M.adjacent r) (M.adjacent s) (M.directed e)).elim
  · exact (sq x y w z (M.directed h) (M.adjacent r) (M.adjacent s)
      (M.adjacent p) (M.adjacent q) (M.directed (M.arrow e))).elim

theorem common (zero : ∀ x y, M.L x y = 0 ↔ x = y) (ne : x ≠ y) (na : ¬M.L x y = 1)
    (u : M.L x z = 1) (v : M.L y z = 1) : M.L x y = 3 ∨ M.L y x = 3 := by
  have t := M.triangle x y z
  rw [u,v] at t
  exact ((by decide +kernel : ∀ i : Label, Legal i 1 1 → i ≠ 0 → i ≠ 1 → i = 3 ∨ i = 4)
    _ t (mt (zero x y).mp ne) na).imp_right (M.arrow)

def geometry (zero : ∀ x y, M.L x y = 0 ↔ x = y)
    (sq : M.Excluded 8) (di : M.Excluded 2) : Geometry X where
  A x y := M.L x y = 1
  R x y := M.L x y = 3
  aSym h := M.sym h
  aNe h e := (by decide : (1 : Label) ≠ 0) (h.symm.trans ((zero _ _).mpr e))
  rNe h e := (by decide : (3 : Label) ≠ 0) (h.symm.trans ((zero _ _).mpr e))
  rNotA h e := (by decide : (3 : Label) ≠ 1) (h.symm.trans e)
  rAsym {x y} h e := by rw [M.turn x y,h] at e; exact (by decide : converse 3 ≠ 3) e
  noTrans {x y z} h e f := by
    have t := M.triangle x y z
    rw [h,e,f] at t
    exact (by decide : ¬Legal 3 3 3) t
  common := M.common zero
  mid {x y} h := M.witness x y 1 1 (by rw [h]; decide)
  unique {_ _ _ _} ne na p q r s := by
    rcases M.common zero ne na p q with t|t
    · exact M.only zero sq di t p q r s
    · exact M.only zero sq di t q p s r
  third {x y} h := M.witness x y 1 1 (by rw [h]; decide)
  signs {x y} ne := by
    have p := (by decide +kernel : ∀ h : Label, h ≠ 0 → Legal h 1 4 ∧ Legal h 1 3)
      _ (mt (zero x y).mp ne)
    obtain ⟨z,u,v⟩ := M.witness x y 1 4 p.1
    exact ⟨⟨z,u,M.arrow v⟩, M.witness x y 1 3 p.2⟩
  aPath {x y} h := by
    obtain ⟨z,u,v⟩ := M.witness x y 3 4 (by rw [h]; decide)
    exact ⟨z,u,M.arrow v⟩

end Table

/-- Neither configuration of two common neighbours of an arrow can occur.
Uniqueness then contradicts the geometry of A-lines. -/
theorem not_representable : ¬Representable (ComplexAlgebra ra1300) := by
  intro h
  obtain ⟨X, ⟨x⟩, ⟨M⟩⟩ := sound.representable_iff.mp h
  have zero : ∀ a b, (asTable M).L a b = 0 ↔ a = b := fun a b =>
    Fin.ext_iff.trans (M.eq_zero_iff a b)
  obtain ⟨y,t,_⟩ := (asTable M).witness x x 1 1 (by rw [(zero x x).mpr rfl]; decide)
  exact (Table.geometry (asTable M) zero (noSquare _ _) (noDiamond _ _)).impossible t

end RACatalog.S2N1.RA1300
