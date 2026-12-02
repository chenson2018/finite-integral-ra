/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0115
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $115_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra115`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra115 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra115)⟩⟧ 0x1f842108154644143612066245041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $115_{3013}$, a representation on 21 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra115Table : List (List (List ℕ)) :=
  [[[0x40008], [0x80010], [0x100020], [0x41], [0x82], [0x104], [0x208], [0x410], [0x820],
    [0x1040], [0x2080], [0x4100], [0x8200], [0x10400], [0x20800], [0x41000], [0x82000],
    [0x104000], [0x8001], [0x10002], [0x20004]],
   [[0x1200], [0x2400], [0x4800], [0x9000], [0x12000], [0x24000], [0x48000], [0x90000],
    [0x120000], [0x40001], [0x80002], [0x100004], [0x9], [0x12], [0x24], [0x48], [0x90],
    [0x120], [0x240], [0x480], [0x900]],
   [[0x8040], [0x10080], [0x20100], [0x40200], [0x80400], [0x100800], [0x1001], [0x2002],
    [0x4004], [0x8008], [0x10010], [0x20020], [0x40040], [0x80080], [0x100100], [0x201],
    [0x402], [0x804], [0x1008], [0x2010], [0x4020]],
   [[0x1b6db6], [0x16db6d], [0xdb6db], [0x1b6db6], [0x16db6d], [0xdb6db], [0x1b6db6],
    [0x16db6d], [0xdb6db], [0x1b6db6], [0x16db6d], [0xdb6db], [0x1b6db6], [0x16db6d], [0xdb6db],
    [0x1b6db6], [0x16db6d], [0xdb6db], [0x1b6db6], [0x16db6d], [0xdb6db]]]

/-- The algebra $115_{3013}$ is representable: the table `ra115Table` is a representation on 21
points, which comes from a colouring of the group `Z21`. -/
theorem representable_ra115 : Representable (ComplexAlgebra ra115) :=
  IntegralAtom.representable_of_fastTable 0x1f842108154644143612066245041041 21
    ra115Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
