/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms1.S0N0

/-!
# The integral relation algebras with 1 atom

This module collects the 1 algebra of the catalog with 1 atom, and lists their
isomorphism classes.
-/

@[expose] public section

namespace RACatalog.Atoms1

open Cslib.RelationAlgebra IntegralAtom

/-- The isomorphism classes of the algebras of the catalog with 1 atom, type by type in the
order of the catalog. -/
def cls : Fin 1 → IsoClass.ofAtoms 1 :=
  fun i => ⟨0, ⟨0, rfl⟩, S0N0.cls i⟩

end RACatalog.Atoms1
