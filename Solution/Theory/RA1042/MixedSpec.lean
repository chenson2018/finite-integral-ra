/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.RA1042.Basic

@[expose] public section

namespace RACatalog.S2N1.RA1042

/-- TODO -/
def Mixed : Prop :=
  ∀ {V : Type} [Finite V] (C : Chart V), C.Good →
    ∀ (x : V) (Y Z : Block), C.cls x ≠ Y → C.cls x ≠ Z → Y ≠ Z →
      ∀ (T : V → Prop), (∀ y, T y → C.cls y = Y ∧ ¬ C.arr y x) →
        (∀ y, C.cls y = Y → C.arr x y → T y) →
        C.Extend fun D f => ∃ w, D.cls w = Z ∧ D.arr (f x) w ∧
          (∀ v, D.arr (f v) w → v = x) ∧ (∀ v, D.arr w (f v) ↔ T v)

/-- TODO -/
def MixedNonempty : Prop :=
  ∀ {V : Type} [Finite V] (C : Chart V), C.Good →
    ∀ (x : V) (Y Z : Block), C.cls x ≠ Y → C.cls x ≠ Z → Y ≠ Z →
      ∀ (T : V → Prop), (∀ y, T y → C.cls y = Y ∧ ¬ C.arr y x) →
        (∀ y, C.cls y = Y → C.arr x y → T y) →
        (∃ y, T y) → C.Extend fun D f => ∃ w, D.cls w = Z ∧ D.arr (f x) w ∧
          (∀ v, D.arr (f v) w → v = x) ∧ (∀ v, D.arr w (f v) ↔ T v)

end RACatalog.S2N1.RA1042
