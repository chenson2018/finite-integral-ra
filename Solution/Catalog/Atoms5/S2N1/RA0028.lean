/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0028
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $28_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra28`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra28 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra28)⟩⟧ 0x82c0502c10244105110421745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $28_{1316}$, a representation on 18 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra28Table : List (List (List ℕ)) :=
  [[[0x2aaaa], [0x15555], [0x2aaaa], [0x15555], [0x2aaaa], [0x15555], [0x2aaaa], [0x15555],
    [0x2aaaa], [0x15555], [0x2aaaa], [0x15555], [0x2aaaa], [0x15555], [0x2aaaa], [0x15555],
    [0x2aaaa], [0x15555]],
   [[0x1040], [0x2080], [0x4100], [0x8200], [0x10400], [0x20800], [0x1001], [0x2002], [0x4004],
    [0x8008], [0x10010], [0x20020], [0x41], [0x82], [0x104], [0x208], [0x410], [0x820]],
   [[0x4104], [0x8208], [0x10410], [0x20820], [0x1041], [0x2082], [0x4104], [0x8208], [0x10410],
    [0x20820], [0x1041], [0x2082], [0x4104], [0x8208], [0x10410], [0x20820], [0x1041], [0x2082]],
   [[0x10410], [0x20820], [0x1041], [0x2082], [0x4104], [0x8208], [0x10410], [0x20820],
    [0x1041], [0x2082], [0x4104], [0x8208], [0x10410], [0x20820], [0x1041], [0x2082], [0x4104],
    [0x8208]]]

/-- The algebra $28_{1316}$ is representable: the table `ra28Table` is a representation on 18
points, which comes from a colouring of the group `Z18`. -/
theorem representable_ra28 : Representable (ComplexAlgebra ra28) :=
  IntegralAtom.representable_of_fastTable 0x82c0502c10244105110421745041041 18
    ra28Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
