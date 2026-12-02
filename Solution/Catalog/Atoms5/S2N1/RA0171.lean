/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0171
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $171_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra171`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra171 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra171)⟩⟧ 0x61a31019a18422011131811c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $171_{1316}$, a representation on 12 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra171Table : List (List (List ℕ)) :=
  [[[0x514], [0xa28], [0x451], [0x8a2], [0x145], [0x28a], [0x514], [0xa28], [0x451], [0x8a2],
    [0x145], [0x28a]],
   [[0x40], [0x80], [0x100], [0x200], [0x400], [0x800], [0x1], [0x2], [0x4], [0x8], [0x10],
    [0x20]],
   [[0x2a], [0x54], [0xa8], [0x150], [0x2a0], [0x540], [0xa80], [0x501], [0xa02], [0x405],
    [0x80a], [0x15]],
   [[0xa80], [0x501], [0xa02], [0x405], [0x80a], [0x15], [0x2a], [0x54], [0xa8], [0x150],
    [0x2a0], [0x540]]]

/-- The algebra $171_{1316}$ is representable: the table `ra171Table` is a representation on 12
points, which comes from a colouring of the group `Z12`. -/
theorem representable_ra171 : Representable (ComplexAlgebra ra171) :=
  IntegralAtom.representable_of_fastTable 0x61a31019a18422011131811c5041041 12
    ra171Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
