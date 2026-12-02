/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2917
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $2917_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2917`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2917 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2917)⟩⟧ 0xbb3bd0b1fdc43bd9d13dcd545041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $2917_{3013}$, a representation on 17 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra2917Table : List (List (List ℕ)) :=
  [[[0x12012], [0x4025], [0x804a], [0x10094], [0x129], [0x252], [0x4a4], [0x948], [0x1290],
    [0x2520], [0x4a40], [0x9480], [0x12900], [0x5201], [0xa402], [0x14804], [0x9009]],
   [[0x5028], [0xa050], [0x140a0], [0x8141], [0x10282], [0x505], [0xa0a], [0x1414], [0x2828],
    [0x5050], [0xa0a0], [0x14140], [0x8281], [0x10502], [0xa05], [0x140a], [0x2814]],
   [[0xcc0], [0x1980], [0x3300], [0x6600], [0xcc00], [0x19800], [0x13001], [0x6003], [0xc006],
    [0x1800c], [0x10019], [0x33], [0x66], [0xcc], [0x198], [0x330], [0x660]],
   [[0x8304], [0x10608], [0xc11], [0x1822], [0x3044], [0x6088], [0xc110], [0x18220], [0x10441],
    [0x883], [0x1106], [0x220c], [0x4418], [0x8830], [0x11060], [0x20c1], [0x4182]]]

/-- The algebra $2917_{3013}$ is representable: the table `ra2917Table` is a representation on 17
points, which comes from a colouring of the group `Z17`. -/
theorem representable_ra2917 : Representable (ComplexAlgebra ra2917) :=
  IntegralAtom.representable_of_fastTable 0xbb3bd0b1fdc43bd9d13dcd545041041 17
    ra2917Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
