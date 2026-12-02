/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0062
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $62_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra62`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra62 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra62)⟩⟧ 0x7ee8ebe4eed28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $62_{65}$, a representation on 13 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra62Table : List (List (List ℕ)) :=
  [[[0x1122], [0x245], [0x48a], [0x914], [0x1228], [0x451], [0x8a2], [0x1144], [0x289], [0x512],
    [0xa24], [0x1448], [0x891]],
   [[0xc0c], [0x1818], [0x1031], [0x63], [0xc6], [0x18c], [0x318], [0x630], [0xc60], [0x18c0],
    [0x1181], [0x303], [0x606]],
   [[0x2d0], [0x5a0], [0xb40], [0x1680], [0xd01], [0x1a02], [0x1405], [0x80b], [0x1016], [0x2d],
    [0x5a], [0xb4], [0x168]]]

/-- The algebra $62_{65}$ is representable: the table `ra62Table` is a representation on 13 points,
which comes from a colouring of the group `Z13`. -/
theorem representable_ra62 : Representable (ComplexAlgebra ra62) :=
  IntegralAtom.representable_of_fastTable 0x7ee8ebe4eed28421 13
    ra62Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
