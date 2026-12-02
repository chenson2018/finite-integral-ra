/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0787
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $787_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra787`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra787 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra787)⟩⟧ 0x16dab90dba5c42a45c139cc0c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $787_{1316}$, a representation on 15 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra787Table : List (List (List ℕ)) :=
  [[[0x1248], [0x2490], [0x4920], [0x1241], [0x2482], [0x4904], [0x1209], [0x2412], [0x4824],
    [0x1049], [0x2092], [0x4124], [0x249], [0x492], [0x924]],
   [[0x420], [0x840], [0x1080], [0x2100], [0x4200], [0x401], [0x802], [0x1004], [0x2008],
    [0x4010], [0x21], [0x42], [0x84], [0x108], [0x210]],
   [[0x116], [0x22c], [0x458], [0x8b0], [0x1160], [0x22c0], [0x4580], [0xb01], [0x1602],
    [0x2c04], [0x5808], [0x3011], [0x6022], [0x4045], [0x8b]],
   [[0x6880], [0x5101], [0x2203], [0x4406], [0x80d], [0x101a], [0x2034], [0x4068], [0xd1],
    [0x1a2], [0x344], [0x688], [0xd10], [0x1a20], [0x3440]]]

/-- The algebra $787_{1316}$ is representable: the table `ra787Table` is a representation on 15
points, which comes from a colouring of the group `Z15`. -/
theorem representable_ra787 : Representable (ComplexAlgebra ra787) :=
  IntegralAtom.representable_of_fastTable 0x16dab90dba5c42a45c139cc0c5041041 15
    ra787Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
