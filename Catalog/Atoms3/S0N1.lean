/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S0N1.RA0001
public import Catalog.Atoms3.S0N1.RA0002
public import Catalog.Atoms3.S0N1.RA0003

/-!
# The integral relation algebras of type ⟨1, 0, 1⟩

This module collects the 3 algebras of the catalog with 0 symmetric diversity atoms and
1 pair of nonsymmetric atoms, and lists their isomorphism classes.
-/

@[expose] public section

namespace RACatalog.S0N1

open Cslib.RelationAlgebra IntegralAtom

/-- The isomorphism classes of the algebras of the catalog of type ⟨1, 0, 1⟩, in the order of
the catalog: `cls i` is the class of the algebra number `i + 1`. -/
def cls : Fin 3 → IsoClass.ofSymmNsymm 0 1 :=
  #v[⟦⟨_, (inferInstance : LawfulAtomStructure ra1)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra2)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra3)⟩⟧].get

end RACatalog.S0N1
