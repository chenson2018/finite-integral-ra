/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0022
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $22_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra22`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra22 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra22)⟩⟧ 0xefc8fec4cc328421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $22_{37}$, a representation on 16 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra22Table : List (List (List ℕ)) :=
  [[[0x1110], [0x2220], [0x4440], [0x8880], [0x1101], [0x2202], [0x4404], [0x8808], [0x1011],
    [0x2022], [0x4044], [0x8088], [0x111], [0x222], [0x444], [0x888]],
   [[0x4ae], [0x95c], [0x12b8], [0x2570], [0x4ae0], [0x95c0], [0x2b81], [0x5702], [0xae04],
    [0x5c09], [0xb812], [0x7025], [0xe04a], [0xc095], [0x812b], [0x257]],
   [[0xea40], [0xd481], [0xa903], [0x5207], [0xa40e], [0x481d], [0x903a], [0x2075], [0x40ea],
    [0x81d4], [0x3a9], [0x752], [0xea4], [0x1d48], [0x3a90], [0x7520]]]

/-- The algebra $22_{37}$ is representable: the table `ra22Table` is a representation on 16 points,
which comes from a colouring of the group `Z16`. -/
theorem representable_ra22 : Representable (ComplexAlgebra ra22) :=
  IntegralAtom.representable_of_fastTable 0xefc8fec4cc328421 16
    ra22Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S1N1
