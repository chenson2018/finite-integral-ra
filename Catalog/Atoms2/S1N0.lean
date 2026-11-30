/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms2.S1N0.RA0001
public import Catalog.Atoms2.S1N0.RA0002

/-!
# The integral relation algebras of type ⟨1, 1, 0⟩

This module collects the 2 algebras of the catalog with 1 symmetric diversity atom and
0 pairs of nonsymmetric atoms, and lists their isomorphism classes.
-/

@[expose] public section

namespace RACatalog.S1N0

open Cslib.RelationAlgebra IntegralAtom

/-- The isomorphism classes of the algebras of the catalog of type ⟨1, 1, 0⟩, in the order of
the catalog: `cls i` is the class of the algebra number `i + 1`. -/
def cls : Fin 2 → IsoClass.ofSymmNsymm 1 0 :=
  #v[⟦⟨_, (inferInstance : LawfulAtomStructure ra1)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra2)⟩⟧].get

end RACatalog.S1N0
