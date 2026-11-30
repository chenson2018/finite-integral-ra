/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S2N0.RA0001
public import Catalog.Atoms3.S2N0.RA0002
public import Catalog.Atoms3.S2N0.RA0003
public import Catalog.Atoms3.S2N0.RA0004
public import Catalog.Atoms3.S2N0.RA0005
public import Catalog.Atoms3.S2N0.RA0006
public import Catalog.Atoms3.S2N0.RA0007

/-!
# The integral relation algebras of type ⟨1, 2, 0⟩

This module collects the 7 algebras of the catalog with 2 symmetric diversity atoms and
0 pairs of nonsymmetric atoms, and lists their isomorphism classes.
-/

@[expose] public section

namespace RACatalog.S2N0

open Cslib.RelationAlgebra IntegralAtom

/-- The isomorphism classes of the algebras of the catalog of type ⟨1, 2, 0⟩, in the order of
the catalog: `cls i` is the class of the algebra number `i + 1`. -/
def cls : Fin 7 → IsoClass.ofSymmNsymm 2 0 :=
  #v[⟦⟨_, (inferInstance : LawfulAtomStructure ra1)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra2)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra3)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra4)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra5)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra6)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra7)⟩⟧].get

end RACatalog.S2N0
