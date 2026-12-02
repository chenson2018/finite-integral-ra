/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0175
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $175_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra175`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra175 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra175)⟩⟧ 0x63e31039b18463072131820c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $175_{1316}$, a representation on 24 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra175Table : List (List (List ℕ)) :=
  [[[0x41040], [0x82080], [0x104100], [0x208200], [0x410400], [0x820800], [0x41001], [0x82002],
    [0x104004], [0x208008], [0x410010], [0x820020], [0x40041], [0x80082], [0x100104],
    [0x200208], [0x400410], [0x800820], [0x1041], [0x2082], [0x4104], [0x8208], [0x10410],
    [0x20820]],
   [[0x514514], [0xa28a28], [0x451451], [0x8a28a2], [0x145145], [0x28a28a], [0x514514],
    [0xa28a28], [0x451451], [0x8a28a2], [0x145145], [0x28a28a], [0x514514], [0xa28a28],
    [0x451451], [0x8a28a2], [0x145145], [0x28a28a], [0x514514], [0xa28a28], [0x451451],
    [0x8a28a2], [0x145145], [0x28a28a]],
   [[0x88aa], [0x11154], [0x222a8], [0x44550], [0x88aa0], [0x111540], [0x222a80], [0x445500],
    [0x88aa00], [0x115401], [0x22a802], [0x455004], [0x8aa008], [0x154011], [0x2a8022],
    [0x550044], [0xaa0088], [0x540111], [0xa80222], [0x500445], [0xa0088a], [0x401115],
    [0x80222a], [0x4455]],
   [[0xaa2200], [0x544401], [0xa88802], [0x511005], [0xa2200a], [0x444015], [0x88802a],
    [0x110055], [0x2200aa], [0x440154], [0x8802a8], [0x100551], [0x200aa2], [0x401544],
    [0x802a88], [0x5511], [0xaa22], [0x15444], [0x2a888], [0x55110], [0xaa220], [0x154440],
    [0x2a8880], [0x551100]]]

/-- The algebra $175_{1316}$ is representable: the table `ra175Table` is a representation on 24
points, which comes from a colouring of the group `Z24`. -/
theorem representable_ra175 : Representable (ComplexAlgebra ra175) :=
  IntegralAtom.representable_of_fastTable 0x63e31039b18463072131820c5041041 24
    ra175Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
