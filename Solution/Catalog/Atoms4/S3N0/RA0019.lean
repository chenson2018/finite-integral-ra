/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0019
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $19_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra19`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra19 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra19)⟩⟧ 0xf8a88124a2f28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $19_{65}$, a representation on 18 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra19Table : List (List (List ℕ)) :=
  [[[0x9c4e], [0x12a95], [0x24723], [0xe271], [0x154aa], [0x2391c], [0x31389], [0x2a552],
    [0x1c8e4], [0x9c4e], [0x12a95], [0x24723], [0xe271], [0x154aa], [0x2391c], [0x31389],
    [0x2a552], [0x1c8e4]],
   [[0x200], [0x400], [0x800], [0x1000], [0x2000], [0x4000], [0x8000], [0x10000], [0x20000],
    [0x1], [0x2], [0x4], [0x8], [0x10], [0x20], [0x40], [0x80], [0x100]],
   [[0x361b0], [0x2d168], [0x1b0d8], [0x30d86], [0x28b45], [0x186c3], [0x6c36], [0x5a2d],
    [0x361b], [0x361b0], [0x2d168], [0x1b0d8], [0x30d86], [0x28b45], [0x186c3], [0x6c36],
    [0x5a2d], [0x361b]]]

/-- The algebra $19_{65}$ is representable: the table `ra19Table` is a representation on 18 points,
which comes from a colouring of the group `Z6xZ3`. -/
theorem representable_ra19 : Representable (ComplexAlgebra ra19) :=
  IntegralAtom.representable_of_fastTable 0xf8a88124a2f28421 18
    ra19Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
