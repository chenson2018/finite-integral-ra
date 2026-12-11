/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2997
public import Solution.Theory.Distinct
public import Solution.Catalog.Atoms5.S4N0.RA2997.Charts
public import Solution.Catalog.Atoms5.S4N0.RA2997.Orders

/-!
# The integral relation algebra $2997_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2997`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2997 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2997)⟩⟧ 0xfb7bd0b1fde47bdbf13def745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2997_{3013}$ is not representable: in a representation, every point has a
hard chart of its far points (`RA2997.covered`, by a census of graphs and boards with
recorded refutations), so that it has 28, 30, 32 or 34 points, each of which is excluded by a trace
certificate (`RA2997.excluded<n>`) (`Solution.Theory.Bounded2997`). -/
theorem not_representable_ra2997 : ¬Representable (ComplexAlgebra ra2997) :=
  IntegralAtom.not_representable_of_bounded2997 (by decide +kernel) (by decide +kernel)
    RA2997.covered RA2997.excluded28 RA2997.excluded30 RA2997.excluded32 RA2997.excluded34

end RACatalog.S4N0
