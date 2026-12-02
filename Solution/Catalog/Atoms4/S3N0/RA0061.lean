/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0061
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $61_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra61`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra61 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra61)⟩⟧ 0xfae8a7e4eef28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $61_{65}$, a representation on 21 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra61Table : List (List (List ℕ)) :=
  [[[0x6a04e], [0x126a5], [0x184863], [0x150271], [0x93528], [0x2431e], [0x8138d], [0x9a942],
    [0x1218f0], [0x9c6a], [0xd4a12], [0x10c784], [0x4e350], [0xa5093], [0x63c24], [0x71a81],
    [0x12849a], [0x11e121], [0x18d409], [0x1424d4], [0xf090c]],
   [[0xd10], [0x141100], [0x19010], [0x6880], [0x8805], [0xc8080], [0x34400], [0x44028],
    [0x40403], [0x1a2000], [0x20141], [0x2019], [0x110006], [0x100a08], [0x100c8], [0x80034],
    [0x5044], [0x80640], [0x1a2], [0x28220], [0x3202]],
   [[0x1952a0], [0xac858], [0x62788], [0xa9506], [0x1642c2], [0x113c41], [0x14a832], [0x121615],
    [0x9e20c], [0x54195], [0x10b0ac], [0xf1062], [0xa0ca9], [0x58564], [0x188313], [0x10654a],
    [0xc2b21], [0x4189e], [0x32a54], [0x1590b], [0xc4f1]]]

/-- The algebra $61_{65}$ is representable: the table `ra61Table` is a representation on 21 points,
which comes from a colouring of the group `Z7:Z3`. -/
theorem representable_ra61 : Representable (ComplexAlgebra ra61) :=
  IntegralAtom.representable_of_fastTable 0xfae8a7e4eef28421 21
    ra61Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
