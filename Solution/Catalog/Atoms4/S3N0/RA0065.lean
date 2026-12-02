/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0065
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $65_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra65`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra65 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra65)⟩⟧ 0xfee8efe4eef28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $65_{65}$, a representation on 19 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra65Table : List (List (List ℕ)) :=
  [[[0x41982], [0x3305], [0x660a], [0xcc14], [0x19828], [0x33050], [0x660a0], [0x4c141],
    [0x18283], [0x30506], [0x60a0c], [0x41419], [0x2833], [0x5066], [0xa0cc], [0x14198],
    [0x28330], [0x50660], [0x20cc1]],
   [[0x3402c], [0x68058], [0x500b1], [0x20163], [0x402c6], [0x58d], [0xb1a], [0x1634], [0x2c68],
    [0x58d0], [0xb1a0], [0x16340], [0x2c680], [0x58d00], [0x31a01], [0x63402], [0x46805],
    [0xd00b], [0x1a016]],
   [[0xa650], [0x14ca0], [0x29940], [0x53280], [0x26501], [0x4ca02], [0x19405], [0x3280a],
    [0x65014], [0x4a029], [0x14053], [0x280a6], [0x5014c], [0x20299], [0x40532], [0xa65],
    [0x14ca], [0x2994], [0x5328]]]

/-- The algebra $65_{65}$ is representable: the table `ra65Table` is a representation on 19 points,
which comes from a colouring of the group `Z19`. -/
theorem representable_ra65 : Representable (ComplexAlgebra ra65) :=
  IntegralAtom.representable_of_fastTable 0xfee8efe4eef28421 19
    ra65Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
