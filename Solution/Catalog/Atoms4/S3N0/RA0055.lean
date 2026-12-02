/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0055
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $55_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra55`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra55 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra55)⟩⟧ 0x7ae8a3e4eef28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $55_{65}$, a representation on 20 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra55Table : List (List (List ℕ)) :=
  [[[0x3887a], [0x16e15], [0xd22ca], [0x4b945], [0x887a3], [0x6e151], [0x22cad], [0xb9454],
    [0x87a38], [0xe1516], [0x2cad2], [0x9454b], [0x7a388], [0x1516e], [0xcad22], [0x454b9],
    [0xa3887], [0x516e1], [0xad22c], [0x54b94]],
   [[0xc0204], [0x49008], [0x8031], [0x612], [0x204c], [0x90084], [0x80310], [0x6120],
    [0x204c0], [0x849], [0x3108], [0x61200], [0x4c02], [0x8490], [0x31080], [0x12006],
    [0x4c020], [0x84900], [0x10803], [0x20061]],
   [[0x7580], [0xa01e0], [0x25d00], [0xb40a0], [0x75800], [0x1e0a], [0x5d002], [0x40a0b],
    [0x58007], [0x1e0a0], [0xd0025], [0xa0b4], [0x80075], [0xe0a01], [0x25d], [0xa0b40],
    [0x758], [0xa01e], [0x25d0], [0xb40a]]]

/-- The algebra $55_{65}$ is representable: the table `ra55Table` is a representation on 20 points,
which comes from a colouring of the group `Z5:Z4`. -/
theorem representable_ra55 : Representable (ComplexAlgebra ra55) :=
  IntegralAtom.representable_of_fastTable 0x7ae8a3e4eef28421 20
    ra55Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
