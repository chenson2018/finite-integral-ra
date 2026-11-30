/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0001
public import Catalog.Atoms5.S0N2.RA0002
public import Catalog.Atoms5.S0N2.RA0003
public import Catalog.Atoms5.S0N2.RA0004
public import Catalog.Atoms5.S0N2.RA0005
public import Catalog.Atoms5.S0N2.RA0006
public import Catalog.Atoms5.S0N2.RA0007
public import Catalog.Atoms5.S0N2.RA0008
public import Catalog.Atoms5.S0N2.RA0009
public import Catalog.Atoms5.S0N2.RA0010
public import Catalog.Atoms5.S0N2.RA0011
public import Catalog.Atoms5.S0N2.RA0012
public import Catalog.Atoms5.S0N2.RA0013
public import Catalog.Atoms5.S0N2.RA0014
public import Catalog.Atoms5.S0N2.RA0015
public import Catalog.Atoms5.S0N2.RA0016
public import Catalog.Atoms5.S0N2.RA0017
public import Catalog.Atoms5.S0N2.RA0018
public import Catalog.Atoms5.S0N2.RA0019
public import Catalog.Atoms5.S0N2.RA0020
public import Catalog.Atoms5.S0N2.RA0021
public import Catalog.Atoms5.S0N2.RA0022
public import Catalog.Atoms5.S0N2.RA0023
public import Catalog.Atoms5.S0N2.RA0024
public import Catalog.Atoms5.S0N2.RA0025
public import Catalog.Atoms5.S0N2.RA0026
public import Catalog.Atoms5.S0N2.RA0027
public import Catalog.Atoms5.S0N2.RA0028
public import Catalog.Atoms5.S0N2.RA0029
public import Catalog.Atoms5.S0N2.RA0030
public import Catalog.Atoms5.S0N2.RA0031
public import Catalog.Atoms5.S0N2.RA0032
public import Catalog.Atoms5.S0N2.RA0033
public import Catalog.Atoms5.S0N2.RA0034
public import Catalog.Atoms5.S0N2.RA0035
public import Catalog.Atoms5.S0N2.RA0036
public import Catalog.Atoms5.S0N2.RA0037
public import Catalog.Atoms5.S0N2.RA0038
public import Catalog.Atoms5.S0N2.RA0039
public import Catalog.Atoms5.S0N2.RA0040
public import Catalog.Atoms5.S0N2.RA0041
public import Catalog.Atoms5.S0N2.RA0042
public import Catalog.Atoms5.S0N2.RA0043
public import Catalog.Atoms5.S0N2.RA0044
public import Catalog.Atoms5.S0N2.RA0045
public import Catalog.Atoms5.S0N2.RA0046
public import Catalog.Atoms5.S0N2.RA0047
public import Catalog.Atoms5.S0N2.RA0048
public import Catalog.Atoms5.S0N2.RA0049
public import Catalog.Atoms5.S0N2.RA0050
public import Catalog.Atoms5.S0N2.RA0051
public import Catalog.Atoms5.S0N2.RA0052
public import Catalog.Atoms5.S0N2.RA0053
public import Catalog.Atoms5.S0N2.RA0054
public import Catalog.Atoms5.S0N2.RA0055
public import Catalog.Atoms5.S0N2.RA0056
public import Catalog.Atoms5.S0N2.RA0057
public import Catalog.Atoms5.S0N2.RA0058
public import Catalog.Atoms5.S0N2.RA0059
public import Catalog.Atoms5.S0N2.RA0060
public import Catalog.Atoms5.S0N2.RA0061
public import Catalog.Atoms5.S0N2.RA0062
public import Catalog.Atoms5.S0N2.RA0063
public import Catalog.Atoms5.S0N2.RA0064
public import Catalog.Atoms5.S0N2.RA0065
public import Catalog.Atoms5.S0N2.RA0066
public import Catalog.Atoms5.S0N2.RA0067
public import Catalog.Atoms5.S0N2.RA0068
public import Catalog.Atoms5.S0N2.RA0069
public import Catalog.Atoms5.S0N2.RA0070
public import Catalog.Atoms5.S0N2.RA0071
public import Catalog.Atoms5.S0N2.RA0072
public import Catalog.Atoms5.S0N2.RA0073
public import Catalog.Atoms5.S0N2.RA0074
public import Catalog.Atoms5.S0N2.RA0075
public import Catalog.Atoms5.S0N2.RA0076
public import Catalog.Atoms5.S0N2.RA0077
public import Catalog.Atoms5.S0N2.RA0078
public import Catalog.Atoms5.S0N2.RA0079
public import Catalog.Atoms5.S0N2.RA0080
public import Catalog.Atoms5.S0N2.RA0081
public import Catalog.Atoms5.S0N2.RA0082
public import Catalog.Atoms5.S0N2.RA0083

/-!
# The integral relation algebras of type ⟨1, 0, 2⟩

This module collects the 83 algebras of the catalog with 0 symmetric diversity atoms and
2 pairs of nonsymmetric atoms, and lists their isomorphism classes.
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The isomorphism classes of the algebras of the catalog of type ⟨1, 0, 2⟩, in the order of
the catalog: `cls i` is the class of the algebra number `i + 1`. -/
def cls : Fin 83 → IsoClass.ofSymmNsymm 0 2 :=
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
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra37)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra38)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra39)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra40)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra41)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra42)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra43)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra44)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra45)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra46)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra47)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra48)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra49)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra50)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra51)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra52)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra53)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra54)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra55)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra56)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra57)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra58)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra59)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra60)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra61)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra62)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra63)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra64)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra65)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra66)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra67)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra68)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra69)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra70)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra71)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra72)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra73)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra74)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra75)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra76)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra77)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra78)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra79)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra80)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra81)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra82)⟩⟧,
    ⟦⟨_, (inferInstance : LawfulAtomStructure ra83)⟩⟧].get

end RACatalog.S0N2
