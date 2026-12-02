/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0027
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $27_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra27`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra27 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra27)⟩⟧ 0x82c0502c102441011104217c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $27_{1316}$, a representation on 18 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra27Table : List (List (List ℕ)) :=
  [[[0x36db6], [0x2db6d], [0x1b6db], [0x36db6], [0x2db6d], [0x1b6db], [0x36db6], [0x2db6d],
    [0x1b6db], [0x36db6], [0x2db6d], [0x1b6db], [0x36db6], [0x2db6d], [0x1b6db], [0x36db6],
    [0x2db6d], [0x1b6db]],
   [[0x200], [0x400], [0x800], [0x1000], [0x2000], [0x4000], [0x8000], [0x10000], [0x20000],
    [0x1], [0x2], [0x4], [0x8], [0x10], [0x20], [0x40], [0x80], [0x100]],
   [[0x1008], [0x2010], [0x4020], [0x8040], [0x10080], [0x20100], [0x201], [0x402], [0x804],
    [0x1008], [0x2010], [0x4020], [0x8040], [0x10080], [0x20100], [0x201], [0x402], [0x804]],
   [[0x8040], [0x10080], [0x20100], [0x201], [0x402], [0x804], [0x1008], [0x2010], [0x4020],
    [0x8040], [0x10080], [0x20100], [0x201], [0x402], [0x804], [0x1008], [0x2010], [0x4020]]]

/-- The algebra $27_{1316}$ is representable: the table `ra27Table` is a representation on 18
points, which comes from a colouring of the group `Z18`. -/
theorem representable_ra27 : Representable (ComplexAlgebra ra27) :=
  IntegralAtom.representable_of_fastTable 0x82c0502c102441011104217c5041041 18
    ra27Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
