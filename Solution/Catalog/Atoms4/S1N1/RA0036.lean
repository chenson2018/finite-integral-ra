/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0036
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $36_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra36`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra36 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra36)⟩⟧ 0xefe8fee4eed28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $36_{37}$, a representation on 21 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra36Table : List (List (List ℕ)) :=
  [[[0x14210a], [0x84215], [0x10842a], [0x10855], [0x210aa], [0x42154], [0x842a8], [0x108550],
    [0x10aa1], [0x21542], [0x42a84], [0x85508], [0x10aa10], [0x15421], [0x2a842], [0x55084],
    [0xaa108], [0x154210], [0xa8421], [0x150842], [0xa1085]],
   [[0x98b4], [0x13168], [0x262d0], [0x4c5a0], [0x98b40], [0x131680], [0x62d01], [0xc5a02],
    [0x18b404], [0x116809], [0x2d013], [0x5a026], [0xb404c], [0x168098], [0xd0131], [0x1a0262],
    [0x1404c5], [0x8098b], [0x101316], [0x262d], [0x4c5a]],
   [[0xb4640], [0x168c80], [0xd1901], [0x1a3202], [0x146405], [0x8c80b], [0x119016], [0x3202d],
    [0x6405a], [0xc80b4], [0x190168], [0x1202d1], [0x405a3], [0x80b46], [0x10168c], [0x2d19],
    [0x5a32], [0xb464], [0x168c8], [0x2d190], [0x5a320]]]

/-- The algebra $36_{37}$ is representable: the table `ra36Table` is a representation on 21 points,
which comes from a colouring of the group `Z21`. -/
theorem representable_ra36 : Representable (ComplexAlgebra ra36) :=
  IntegralAtom.representable_of_fastTable 0xefe8fee4eed28421 21
    ra36Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S1N1
