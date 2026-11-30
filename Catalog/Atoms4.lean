/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1
public import Catalog.Atoms4.S3N0

/-!
# The integral relation algebras with 4 atoms

This module collects the 102 algebras of the catalog with 4 atoms, and lists their
isomorphism classes.
-/

@[expose] public section

namespace RACatalog.Atoms4

open Cslib.RelationAlgebra IntegralAtom

/-- The isomorphism classes of the algebras of the catalog with 4 atoms, type by type in the
order of the catalog. -/
def cls : Fin 37 ⊕ Fin 65 → IsoClass.ofAtoms 4 :=
  Sum.elim (fun i => ⟨1, ⟨1, rfl⟩, S1N1.cls i⟩)
    (fun i => ⟨3, ⟨0, rfl⟩, S3N0.cls i⟩)

end RACatalog.Atoms4
