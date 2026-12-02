/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0564
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $564_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra564`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra564 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra564)⟩⟧ 0xa2d9902c9d4459dff1194f1c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $564_{1316}$, a representation on 27 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra564Table : List (List (List ℕ)) :=
  [[[0x4024e], [0x80495], [0x100923], [0x201071], [0x4020aa], [0x80411c], [0x1008189],
    [0x2010152], [0x40200e4], [0x49c01], [0x92a02], [0x124604], [0x20e208], [0x415410],
    [0x823820], [0x1031240], [0x202a480], [0x401c900], [0x1380201], [0x2540402], [0x48c0804],
    [0x1c41008], [0x2a82010], [0x4704020], [0x6248040], [0x5490080], [0x3920100]],
   [[0x1389db0], [0x2552b68], [0x48e46d8], [0x1c4e386], [0x2a95545], [0x47238c3], [0x6271236],
    [0x54aa42d], [0x391c81b], [0x13b604e], [0x256d095], [0x48db123], [0x1c70c71], [0x2aa8aaa],
    [0x471871c], [0x6246d89], [0x5485b52], [0x39036e4], [0x6c09c4e], [0x5a12a95], [0x3624723],
    [0x618e271], [0x51554aa], [0x30e391c], [0xdb1389], [0xb6a552], [0x6dc8e4]],
   [[0x2822000], [0x420c000], [0x1411000], [0x4090800], [0x1120200], [0x2048400], [0x504400],
    [0x841800], [0x282200], [0x44000a0], [0x1800108], [0x2200050], [0x2100102], [0x4040044],
    [0x1080081], [0x880014], [0x300021], [0x44000a], [0x14110], [0x21060], [0xa088], [0x20484],
    [0x8901], [0x10242], [0x2822], [0x420c], [0x1411]],
   [[0x4414000], [0x1821000], [0x220a000], [0x2120400], [0x4048800], [0x1090200], [0x882800],
    [0x304200], [0x441400], [0x2800110], [0x4200060], [0x1400088], [0x4080084], [0x1100101],
    [0x2040042], [0x500022], [0x84000c], [0x280011], [0x220a0], [0xc108], [0x11050], [0x10902],
    [0x20244], [0x8481], [0x4414], [0x1821], [0x220a]]]

/-- The algebra $564_{1316}$ is representable: the table `ra564Table` is a representation on 27
points, which comes from a colouring of the group `Z3xZ3xZ3`. -/
theorem representable_ra564 : Representable (ComplexAlgebra ra564) :=
  IntegralAtom.representable_of_fastTable 0xa2d9902c9d4459dff1194f1c5041041 27
    ra564Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
