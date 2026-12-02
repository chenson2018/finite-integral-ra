/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0409
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $409_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra409`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra409 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra409)⟩⟧ 0x18c98d0ce0c6418d9c10c6c645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $409_{1316}$, a representation on 18 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra409Table : List (List (List ℕ)) :=
  [[[0x2820a], [0x10415], [0x2082a], [0x1055], [0x20aa], [0x4154], [0x82a8], [0x10550],
    [0x20aa0], [0x1541], [0x2a82], [0x5504], [0xaa08], [0x15410], [0x2a820], [0x15041],
    [0x2a082], [0x14105]],
   [[0x28a0], [0x5140], [0xa280], [0x14500], [0x28a00], [0x11401], [0x22802], [0x5005],
    [0xa00a], [0x14014], [0x28028], [0x10051], [0x200a2], [0x145], [0x28a], [0x514], [0xa28],
    [0x1450]],
   [[0x454], [0x8a8], [0x1150], [0x22a0], [0x4540], [0x8a80], [0x11500], [0x22a00], [0x5401],
    [0xa802], [0x15004], [0x2a008], [0x14011], [0x28022], [0x10045], [0x2008a], [0x115],
    [0x22a]],
   [[0x15100], [0x2a200], [0x14401], [0x28802], [0x11005], [0x2200a], [0x4015], [0x802a],
    [0x10054], [0x200a8], [0x151], [0x2a2], [0x544], [0xa88], [0x1510], [0x2a20], [0x5440],
    [0xa880]]]

/-- The algebra $409_{1316}$ is representable: the table `ra409Table` is a representation on 18
points, which comes from a colouring of the group `Z18`. -/
theorem representable_ra409 : Representable (ComplexAlgebra ra409) :=
  IntegralAtom.representable_of_fastTable 0x18c98d0ce0c6418d9c10c6c645041041 18
    ra409Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
