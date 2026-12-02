/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0443
public import Solution.Theory.Distinct
public import Solution.Theory.TriangleFreeSplit

/-!
# The integral relation algebra $443_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra443`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra443 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra443)⟩⟧ 0x18fdad0fe1ce459dbf12cef7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $443_{1316}$ is representable: it is a triangle-free split, in the sense of
`Solution.Theory.TriangleFreeSplit`, of the algebra $17_{37}$, whose symmetric atom is split into
`a` and `b` so that `bbb` is the only triangle of diversity atoms that is no longer a cycle. The
representation is built one point at a time from fresh witnesses in the valuation representation of
$17_{37}$ with the period 2 and the base 3, given by its rows. -/
theorem representable_ra443 : Representable (ComplexAlgebra ra443) :=
  IntegralAtom.representable_of_triangleFreeSplit 2 1 2 3 [[0, 1, 1], [0, 2, 3]]
    (by decide +kernel) (by decide +kernel)

end RACatalog.S2N1
