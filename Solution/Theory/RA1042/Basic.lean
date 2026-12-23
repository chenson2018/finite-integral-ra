/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1042
public import Solution.Theory.CycleCode

@[expose] public section

namespace RACatalog.S2N1.RA1042

open Cslib.RelationAlgebra IntegralAtom

abbrev Block := Fin 3

structure Chart (V : Type) where
  cls : V → Block
  arr : V → V → Prop
  sep : ∀ {x y}, arr x y → cls x ≠ cls y
  asymm : ∀ {x y}, arr x y → ¬ arr y x
  acyc : ∀ {x y z}, arr x y → arr y z → ¬ arr z x
  fork : ∀ {x y z}, arr x y → arr x z → cls y ≠ cls z → arr y z ∨ arr z y

namespace Chart

variable {V W U : Type} (C : Chart V)

def CP : Prop := ∀ ⦃x y⦄, C.arr x y → ∃ z, C.arr z x ∧ C.arr z y

def S : Prop := ∀ ⦃x y⦄, x ≠ y → C.cls x = C.cls y → ∃ z, C.arr x z ∧ C.arr z y

def Incoming : Prop :=
  ∀ x i, C.cls x ≠ i → ∃ z, C.cls z = i ∧ C.arr z x

def Outgoing : Prop := ∀ x, ∃ z, C.arr x z

structure Good : Prop where
  cp : C.CP
  s : C.S
  incoming : C.Incoming
  outgoing : C.Outgoing

def Neutral (x y : V) : Prop := C.cls x ≠ C.cls y ∧ ¬C.arr x y ∧ ¬C.arr y x

structure Embeds (D : Chart W) (f : V → W) : Prop where
  inj : Function.Injective f
  cls : ∀ x, D.cls (f x) = C.cls x
  arr : ∀ x y, D.arr (f x) (f y) ↔ C.arr x y

variable {C} {D : Chart W} {E : Chart U} {f : V → W} {g : W → U}

theorem Embeds.trans (h : C.Embeds D f) (k : D.Embeds E g) : C.Embeds E (g ∘ f) :=
  ⟨k.inj.comp h.inj, fun x => (k.cls _).trans (h.cls x),
    fun x y => (k.arr _ _).trans (h.arr x y)⟩

theorem Embeds.refl (A : Chart V) : A.Embeds A id := ⟨Function.injective_id, fun _ => rfl,
  fun _ _ => Iff.rfl⟩

theorem Embeds.neutral (h : C.Embeds D f) {x y} : D.Neutral (f x) (f y) ↔ C.Neutral x y := by
  simp only [Neutral, h.cls, h.arr]

variable (C)

open Classical in
noncomputable def label (x y : V) : ℕ :=
  if x = y then 0 else if C.cls x = C.cls y then 2 else
    if C.arr x y then 3 else if C.arr y x then 4 else 1

theorem Embeds.label {A : Chart V} (h : A.Embeds D f) (x y : V) :
    D.label (f x) (f y) = A.label x y := by
  unfold Chart.label
  split_ifs <;> first | rfl | grind [h.inj.eq_iff, h.cls, h.arr]

def Extend (P : ∀ {W : Type}, Chart W → (V → W) → Prop) : Prop :=
  ∃ (W : Type) (_ : Finite W) (D : Chart W) (f : V → W), C.Embeds D f ∧ D.Good ∧ P D f

end Chart

abbrev code : CycleCode :=
  (⟨_, cycleCodeSound _⟩ : (c : CycleCode) × c.Sound ra1042).1

def sound : code.Sound ra1042 := cycleCodeSound _

def CanExtend : Prop :=
  ∀ {V : Type} [Finite V] (C : Chart V), C.Good →
    ∀ (x y : V) (a b : Fin code.k), code.cyc a b (C.label x y) = true →
      C.Extend fun D f => ∃ z, D.label (f x) z = a.val ∧ D.label z (f y) = b.val

end RACatalog.S2N1.RA1042
