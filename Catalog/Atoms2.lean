/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms2.S1N0

/-!
# The integral relation algebras with 2 atoms

This module collects the 2 algebras of the catalog with 2 atoms, and lists their
isomorphism classes.
-/

@[expose] public section

namespace RACatalog.Atoms2

open Cslib.RelationAlgebra IntegralAtom

/-- The isomorphism classes of the algebras of the catalog with 2 atoms, type by type in the
order of the catalog. -/
def cls : Fin 2 → IsoClass.ofAtoms 2 :=
  fun i => ⟨1, ⟨0, rfl⟩, S1N0.cls i⟩

end RACatalog.Atoms2
