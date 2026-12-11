/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2963
public import Solution.Theory.Distinct
public import Solution.Catalog.Atoms5.S4N0.RA2963.Sizes
public import Solution.Catalog.Atoms5.S4N0.RA2963.Types

/-!
# The integral relation algebra $2963_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2963`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2963 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2963)⟩⟧ 0x1bb3bd0b1fde43bdbf13def745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2963_{3013}$ is not representable: a representation would be finite, with five
neighbours of the atom `c` at each point (`RA2963.four`), and the graph of `c` on the points
at the atom `d` from a point would be one of a census, each of which is excluded
(`RA2963.size4` to `RA2963.size7`), by boards with recorded refutations among others
(`Solution.Theory.Bounded2963`). -/
theorem not_representable_ra2963 : ¬Representable (ComplexAlgebra ra2963) :=
  IntegralAtom.not_representable_of_bounded2963 (by decide +kernel) (by decide +kernel)
    RA2963.four RA2963.size4 RA2963.size5 RA2963.size6 RA2963.size7

end RACatalog.S4N0
