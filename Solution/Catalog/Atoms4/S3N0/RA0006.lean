/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0006
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $6_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra6`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra6 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra6)⟩⟧ 0xf888834484328421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $6_{65}$, a representation on 18 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra6Table : List (List (List ℕ)) :=
  [[[0x1040], [0x2080], [0x4100], [0x8200], [0x10400], [0x20800], [0x1001], [0x2002], [0x4004],
    [0x8008], [0x10010], [0x20020], [0x41], [0x82], [0x104], [0x208], [0x410], [0x820]],
   [[0x8208], [0x10410], [0x20820], [0x1041], [0x2082], [0x4104], [0x8208], [0x10410],
    [0x20820], [0x1041], [0x2082], [0x4104], [0x8208], [0x10410], [0x20820], [0x1041], [0x2082],
    [0x4104]],
   [[0x36db6], [0x2db6d], [0x1b6db], [0x36db6], [0x2db6d], [0x1b6db], [0x36db6], [0x2db6d],
    [0x1b6db], [0x36db6], [0x2db6d], [0x1b6db], [0x36db6], [0x2db6d], [0x1b6db], [0x36db6],
    [0x2db6d], [0x1b6db]]]

/-- The algebra $6_{65}$ is representable: the table `ra6Table` is a representation on 18 points,
which comes from a colouring of the group `Z18`. -/
theorem representable_ra6 : Representable (ComplexAlgebra ra6) :=
  IntegralAtom.representable_of_fastTable 0xf888834484328421 18
    ra6Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
