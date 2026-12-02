/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0197
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $197_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra197`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra197 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra197)⟩⟧ 0x11410504554641153610466645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $197_{3013}$, a representation on 21 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra197Table : List (List (List ℕ)) :=
  [[[0x10a142], [0x14285], [0x2850a], [0x50a14], [0xa1428], [0x142850], [0x850a1], [0x10a142],
    [0x14285], [0x2850a], [0x50a14], [0xa1428], [0x142850], [0x850a1], [0x10a142], [0x14285],
    [0x2850a], [0x50a14], [0xa1428], [0x142850], [0x850a1]],
   [[0x60c18], [0xc1830], [0x183060], [0x1060c1], [0xc183], [0x18306], [0x3060c], [0x60c18],
    [0xc1830], [0x183060], [0x1060c1], [0xc183], [0x18306], [0x3060c], [0x60c18], [0xc1830],
    [0x183060], [0x1060c1], [0xc183], [0x18306], [0x3060c]],
   [[0x91224], [0x122448], [0x44891], [0x89122], [0x112244], [0x24489], [0x48912], [0x91224],
    [0x122448], [0x44891], [0x89122], [0x112244], [0x24489], [0x48912], [0x91224], [0x122448],
    [0x44891], [0x89122], [0x112244], [0x24489], [0x48912]],
   [[0x4080], [0x8100], [0x10200], [0x20400], [0x40800], [0x81000], [0x102000], [0x4001],
    [0x8002], [0x10004], [0x20008], [0x40010], [0x80020], [0x100040], [0x81], [0x102], [0x204],
    [0x408], [0x810], [0x1020], [0x2040]]]

/-- The algebra $197_{3013}$ is representable: the table `ra197Table` is a representation on 21
points, which comes from a colouring of the group `Z21`. -/
theorem representable_ra197 : Representable (ComplexAlgebra ra197) :=
  IntegralAtom.representable_of_fastTable 0x11410504554641153610466645041041 21
    ra197Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
