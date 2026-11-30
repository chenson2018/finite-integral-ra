/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2
public import Catalog.Atoms5.S2N1
public import Catalog.Atoms5.S4N0

/-!
# The integral relation algebras with 5 atoms

This module collects the 4412 algebras of the catalog with 5 atoms, and lists their
isomorphism classes.
-/

@[expose] public section

namespace RACatalog.Atoms5

open Cslib.RelationAlgebra IntegralAtom

/-- The isomorphism classes of the algebras of the catalog with 5 atoms, type by type in the
order of the catalog. -/
def cls : Fin 83 ⊕ Fin 1316 ⊕ Fin 3013 → IsoClass.ofAtoms 5 :=
  Sum.elim (fun i => ⟨0, ⟨2, rfl⟩, S0N2.cls i⟩)
    (Sum.elim (fun i => ⟨2, ⟨1, rfl⟩, S2N1.cls i⟩)
    (fun i => ⟨4, ⟨0, rfl⟩, S4N0.cls i⟩))

end RACatalog.Atoms5
