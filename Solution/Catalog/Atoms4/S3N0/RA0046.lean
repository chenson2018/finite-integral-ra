/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0046
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $46_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra46`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra46 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra46)⟩⟧ 0x5a68a7e46ef28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $46_{65}$, a representation on 20 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra46Table : List (List (List ℕ)) :=
  [[[0x85b42], [0xb685], [0x16d0a], [0x2da14], [0x5b428], [0xb6850], [0x6d0a1], [0xda142],
    [0xb4285], [0x6850b], [0xd0a16], [0xa142d], [0x4285b], [0x850b6], [0xa16d], [0x142da],
    [0x285b4], [0x50b68], [0xa16d0], [0x42da1]],
   [[0x32498], [0x64930], [0xc9260], [0x924c1], [0x24983], [0x49306], [0x9260c], [0x24c19],
    [0x49832], [0x93064], [0x260c9], [0x4c192], [0x98324], [0x30649], [0x60c92], [0xc1924],
    [0x83249], [0x6493], [0xc926], [0x1924c]],
   [[0x48024], [0x90048], [0x20091], [0x40122], [0x80244], [0x489], [0x912], [0x1224], [0x2448],
    [0x4890], [0x9120], [0x12240], [0x24480], [0x48900], [0x91200], [0x22401], [0x44802],
    [0x89004], [0x12009], [0x24012]]]

/-- The algebra $46_{65}$ is representable: the table `ra46Table` is a representation on 20 points,
which comes from a colouring of the group `Z20`. -/
theorem representable_ra46 : Representable (ComplexAlgebra ra46) :=
  IntegralAtom.representable_of_fastTable 0x5a68a7e46ef28421 20
    ra46Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
