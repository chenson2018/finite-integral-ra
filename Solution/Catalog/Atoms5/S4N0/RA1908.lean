/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1908
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $1908_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1908`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1908 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1908)⟩⟧ 0x11329d03265642a45d11d6d7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $1908_{3013}$, a representation on 16 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra1908Table : List (List (List ℕ)) :=
  [[[0x903a], [0x3065], [0x60ca], [0xc095], [0x3a9], [0x653], [0xca6], [0x95c], [0x3a90],
    [0x6530], [0xca60], [0x95c0], [0xa903], [0x5306], [0xa60c], [0x5c09]],
   [[0xa04], [0x508], [0xa01], [0x502], [0xa040], [0x5080], [0xa010], [0x5020], [0x40a],
    [0x805], [0x10a], [0x205], [0x40a0], [0x8050], [0x10a0], [0x2050]],
   [[0x4140], [0x8280], [0x1410], [0x2820], [0x1404], [0x2808], [0x4101], [0x8202], [0x4041],
    [0x8082], [0x1014], [0x2028], [0x414], [0x828], [0x141], [0x282]],
   [[0x2480], [0x4810], [0x8120], [0x1240], [0x4802], [0x8104], [0x1208], [0x2401], [0x8024],
    [0x1048], [0x2081], [0x4012], [0x248], [0x481], [0x812], [0x124]]]

/-- The algebra $1908_{3013}$ is representable: the table `ra1908Table` is a representation on 16
points, which comes from a colouring of the group `Z4xZ4`. -/
theorem representable_ra1908 : Representable (ComplexAlgebra ra1908) :=
  IntegralAtom.representable_of_fastTable 0x11329d03265642a45d11d6d7c5041041 16
    ra1908Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
