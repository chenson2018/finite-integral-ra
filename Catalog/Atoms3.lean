/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S0N1
public import Catalog.Atoms3.S2N0

/-!
# The integral relation algebras with 3 atoms

This module collects the 10 algebras of the catalog with 3 atoms, and lists their
isomorphism classes.
-/

@[expose] public section

namespace RACatalog.Atoms3

open Cslib.RelationAlgebra IntegralAtom

/-- The isomorphism classes of the algebras of the catalog with 3 atoms, type by type in the
order of the catalog. -/
def cls : Fin 3 ⊕ Fin 7 → IsoClass.ofAtoms 3 :=
  Sum.elim (fun i => ⟨0, ⟨1, rfl⟩, S0N1.cls i⟩)
    (fun i => ⟨2, ⟨0, rfl⟩, S2N0.cls i⟩)

end RACatalog.Atoms3
