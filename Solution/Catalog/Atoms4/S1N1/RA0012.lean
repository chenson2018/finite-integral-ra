/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0012
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $12_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra12`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra12 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra12)⟩⟧ 0xcd28dc2422f28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $12_{37}$, a representation on 21 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra12Table : List (List (List ℕ)) :=
  [[[0x1b6db6], [0x16db6d], [0xdb6db], [0x1b6db6], [0x16db6d], [0xdb6db], [0x1b6db6],
    [0x16db6d], [0xdb6db], [0x1b6db6], [0x16db6d], [0xdb6db], [0x1b6db6], [0x16db6d], [0xdb6db],
    [0x1b6db6], [0x16db6d], [0xdb6db], [0x1b6db6], [0x16db6d], [0xdb6db]],
   [[0x1048], [0x2090], [0x4120], [0x8240], [0x10480], [0x20900], [0x41200], [0x82400],
    [0x104800], [0x9001], [0x12002], [0x24004], [0x48008], [0x90010], [0x120020], [0x40041],
    [0x80082], [0x100104], [0x209], [0x412], [0x824]],
   [[0x48200], [0x90400], [0x120800], [0x41001], [0x82002], [0x104004], [0x8009], [0x10012],
    [0x20024], [0x40048], [0x80090], [0x100120], [0x241], [0x482], [0x904], [0x1208], [0x2410],
    [0x4820], [0x9040], [0x12080], [0x24100]]]

/-- The algebra $12_{37}$ is representable: the table `ra12Table` is a representation on 21 points,
which comes from a colouring of the group `Z21`. -/
theorem representable_ra12 : Representable (ComplexAlgebra ra12) :=
  IntegralAtom.representable_of_fastTable 0xcd28dc2422f28421 21
    ra12Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S1N1
