/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0017
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $17_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra17`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra17 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra17)⟩⟧ 0x83c2103c108441033120831c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $17_{1316}$, a representation on 24 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra17Table : List (List (List ℕ)) :=
  [[[0x240048], [0x480090], [0x900120], [0x200241], [0x400482], [0x800904], [0x1209], [0x2412],
    [0x4824], [0x9048], [0x12090], [0x24120], [0x48240], [0x90480], [0x120900], [0x241200],
    [0x482400], [0x904800], [0x209001], [0x412002], [0x824004], [0x48009], [0x90012],
    [0x120024]],
   [[0x9200], [0x12400], [0x24800], [0x49000], [0x92000], [0x124000], [0x248000], [0x490000],
    [0x920000], [0x240001], [0x480002], [0x900004], [0x200009], [0x400012], [0x800024], [0x49],
    [0x92], [0x124], [0x248], [0x490], [0x920], [0x1240], [0x2480], [0x4900]],
   [[0x492492], [0x924924], [0x249249], [0x492492], [0x924924], [0x249249], [0x492492],
    [0x924924], [0x249249], [0x492492], [0x924924], [0x249249], [0x492492], [0x924924],
    [0x249249], [0x492492], [0x924924], [0x249249], [0x492492], [0x924924], [0x249249],
    [0x492492], [0x924924], [0x249249]],
   [[0x924924], [0x249249], [0x492492], [0x924924], [0x249249], [0x492492], [0x924924],
    [0x249249], [0x492492], [0x924924], [0x249249], [0x492492], [0x924924], [0x249249],
    [0x492492], [0x924924], [0x249249], [0x492492], [0x924924], [0x249249], [0x492492],
    [0x924924], [0x249249], [0x492492]]]

/-- The algebra $17_{1316}$ is representable: the table `ra17Table` is a representation on 24
points, which comes from a colouring of the group `Z24`. -/
theorem representable_ra17 : Representable (ComplexAlgebra ra17) :=
  IntegralAtom.representable_of_fastTable 0x83c2103c108441033120831c5041041 24
    ra17Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
