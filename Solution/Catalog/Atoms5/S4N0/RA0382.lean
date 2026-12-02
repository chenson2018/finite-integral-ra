/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0382
public import Solution.Theory.Distinct
public import Solution.Theory.MarkedUltrametric

/-!
# The integral relation algebra $382_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra382`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra382 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra382)⟩⟧ 0x1fc4ad0c7dce449cff12cef7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $382_{3013}$ is representable: the list gives the roles of its atoms in a marked
ultrametric space, a representation on the natural numbers in which the hue of a pair is given by
the distance of its points and one hue is split into a marked and an unmarked atom, so that no
triangle has three hues; a triangle with two marked edges has no third marked edge if the first flag
holds, and no third edge of the role `4` if the second does. -/
theorem representable_ra382 : Representable (ComplexAlgebra ra382) :=
  IntegralAtom.representable_of_markedUltrametric [0, 1, 2, 3, 4] false true (by decide +kernel)

end RACatalog.S4N0
