/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0001
public import Catalog.Atoms4.S1N1.RA0002
public import Catalog.Atoms4.S1N1.RA0003
public import Catalog.Atoms4.S1N1.RA0004
public import Catalog.Atoms4.S1N1.RA0005
public import Catalog.Atoms4.S1N1.RA0006
public import Catalog.Atoms4.S1N1.RA0007
public import Catalog.Atoms4.S1N1.RA0008
public import Catalog.Atoms4.S1N1.RA0009
public import Catalog.Atoms4.S1N1.RA0010
public import Catalog.Atoms4.S1N1.RA0011
public import Catalog.Atoms4.S1N1.RA0012
public import Catalog.Atoms4.S1N1.RA0013
public import Catalog.Atoms4.S1N1.RA0014
public import Catalog.Atoms4.S1N1.RA0015
public import Catalog.Atoms4.S1N1.RA0016
public import Catalog.Atoms4.S1N1.RA0017
public import Catalog.Atoms4.S1N1.RA0018
public import Catalog.Atoms4.S1N1.RA0019
public import Catalog.Atoms4.S1N1.RA0020
public import Catalog.Atoms4.S1N1.RA0021
public import Catalog.Atoms4.S1N1.RA0022
public import Catalog.Atoms4.S1N1.RA0023
public import Catalog.Atoms4.S1N1.RA0024
public import Catalog.Atoms4.S1N1.RA0025
public import Catalog.Atoms4.S1N1.RA0026
public import Catalog.Atoms4.S1N1.RA0027
public import Catalog.Atoms4.S1N1.RA0028
public import Catalog.Atoms4.S1N1.RA0029
public import Catalog.Atoms4.S1N1.RA0030
public import Catalog.Atoms4.S1N1.RA0031
public import Catalog.Atoms4.S1N1.RA0032
public import Catalog.Atoms4.S1N1.RA0033
public import Catalog.Atoms4.S1N1.RA0034
public import Catalog.Atoms4.S1N1.RA0035
public import Catalog.Atoms4.S1N1.RA0036
public import Catalog.Atoms4.S1N1.RA0037

/-!
# The integral relation algebras of type ⟨1, 1, 1⟩

This module collects the 37 algebras of the catalog with 1 symmetric diversity atom and
1 pair of nonsymmetric atoms, and lists their isomorphism classes.
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The isomorphism classes of the algebras of the catalog of type ⟨1, 1, 1⟩, in the order of
the catalog: `cls i` is the class of the algebra number `i + 1`. -/
def cls : Fin 37 → IsoClass.ofSymmNsymm 1 1 :=
  #v[⟦⟨_, (inferInstance : LawfulAtomStructure ra1)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra2)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra3)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra4)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra5)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra6)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra7)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra8)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra9)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra10)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra11)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra12)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra13)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra14)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra15)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra16)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra17)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra18)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra19)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra20)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra21)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra22)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra23)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra24)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra25)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra26)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra27)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra28)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra29)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra30)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra31)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra32)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra33)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra34)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra35)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra36)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra37)⟩⟧].get

end RACatalog.S1N1
