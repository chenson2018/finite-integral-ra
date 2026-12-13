/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/
module
public import Solution.Theory.RA1248.Edge
public import Solution.Theory.CycleCode
public import Catalog.Atoms5.S2N1.RA1248

@[expose] public section
namespace RACatalog.S2N1.RA1248
open Network
open Cslib.RelationAlgebra IntegralAtom

def C : CycleCode := (⟨_, cycleCodeSound _⟩ : (c : CycleCode) × c.Sound ra1248).1
def sound : C.Sound ra1248 := (⟨_, cycleCodeSound _⟩ : (c : CycleCode) × c.Sound ra1248).2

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

theorem not_representable :
    ¬Representable (ComplexAlgebra ra1248) := by
  intro h
  obtain ⟨X, ⟨x⟩, ⟨M⟩⟩ := sound.representable_iff.mp h
  have e : (asTable M).L x x = 0 := Fin.ext ((M.eq_zero_iff x x).mpr rfl)
  obtain ⟨y,t,_⟩ := (asTable M).witness x x 1 1 (by rw [e]; decide)
  exact noEdge X (asTable M) x y (by unfold Network.Table.Has; rw [t]; rfl)

end RACatalog.S2N1.RA1248
