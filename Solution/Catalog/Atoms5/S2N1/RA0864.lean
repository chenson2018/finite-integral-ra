/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0864
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $864_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra864`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra864 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra864)⟩⟧ 0x1edabd0dfa5e42a45c13dec6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $864_{1316}$ is representable: the table is a representation on 27 points, which is
the association scheme number 395 of order 27 in the classification of Hanaki and Miyamoto. -/
theorem representable_ra864 : Representable (ComplexAlgebra ra864) :=
  IntegralAtom.representable_of_table
    [[0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4],
     [2, 0, 2, 3, 3, 3, 3, 4, 4, 4, 4, 1, 1, 1, 1, 4, 4, 4, 4, 1, 1, 1, 1, 3, 3, 3, 3],
     [2, 2, 0, 4, 4, 4, 4, 3, 3, 3, 3, 4, 4, 4, 4, 1, 1, 1, 1, 3, 3, 3, 3, 1, 1, 1, 1],
     [1, 4, 3, 0, 1, 3, 4, 3, 3, 4, 4, 1, 1, 3, 4, 2, 1, 3, 3, 2, 1, 4, 4, 1, 1, 3, 4],
     [1, 4, 3, 1, 0, 4, 3, 3, 3, 4, 4, 3, 4, 1, 1, 3, 3, 2, 1, 4, 4, 2, 1, 3, 4, 1, 1],
     [1, 4, 3, 4, 3, 0, 1, 4, 4, 3, 3, 4, 1, 1, 3, 3, 2, 1, 3, 1, 4, 4, 2, 4, 1, 1, 3],
     [1, 4, 3, 3, 4, 1, 0, 4, 4, 3, 3, 1, 3, 4, 1, 1, 3, 3, 2, 4, 2, 1, 4, 1, 3, 4, 1],
     [1, 3, 4, 4, 4, 3, 3, 0, 1, 3, 4, 1, 3, 3, 2, 3, 4, 1, 1, 1, 4, 3, 1, 1, 2, 4, 4],
     [1, 3, 4, 4, 4, 3, 3, 1, 0, 4, 3, 3, 2, 1, 3, 1, 1, 3, 4, 3, 1, 1, 4, 4, 4, 1, 2],
     [1, 3, 4, 3, 3, 4, 4, 4, 3, 0, 1, 2, 1, 3, 3, 1, 3, 4, 1, 4, 3, 1, 1, 4, 1, 2, 4],
     [1, 3, 4, 3, 3, 4, 4, 3, 4, 1, 0, 3, 3, 2, 1, 4, 1, 1, 3, 1, 1, 4, 3, 2, 4, 4, 1],
     [4, 1, 3, 1, 4, 3, 1, 1, 4, 2, 4, 0, 3, 1, 4, 4, 1, 1, 3, 3, 4, 3, 4, 3, 3, 2, 1],
     [4, 1, 3, 1, 3, 1, 4, 4, 2, 1, 4, 4, 0, 3, 1, 3, 4, 1, 1, 4, 3, 4, 3, 1, 3, 3, 2],
     [4, 1, 3, 4, 1, 1, 3, 4, 1, 4, 2, 1, 4, 0, 3, 1, 3, 4, 1, 3, 4, 3, 4, 2, 1, 3, 3],
     [4, 1, 3, 3, 1, 4, 1, 2, 4, 4, 1, 3, 1, 4, 0, 1, 1, 3, 4, 4, 3, 4, 3, 3, 2, 1, 3],
     [4, 3, 1, 2, 4, 4, 1, 4, 1, 1, 3, 3, 4, 1, 1, 0, 3, 1, 4, 2, 3, 3, 1, 4, 3, 4, 3],
     [4, 3, 1, 1, 4, 2, 4, 3, 1, 4, 1, 1, 3, 4, 1, 4, 0, 3, 1, 3, 3, 1, 2, 3, 4, 3, 4],
     [4, 3, 1, 4, 2, 1, 4, 1, 4, 3, 1, 1, 1, 3, 4, 1, 4, 0, 3, 3, 1, 2, 3, 4, 3, 4, 3],
     [4, 3, 1, 4, 1, 4, 2, 1, 3, 1, 4, 4, 1, 1, 3, 3, 1, 4, 0, 1, 2, 3, 3, 3, 4, 3, 4],
     [3, 1, 4, 2, 3, 1, 3, 1, 4, 3, 1, 4, 3, 4, 3, 2, 4, 4, 1, 0, 4, 1, 3, 3, 4, 1, 1],
     [3, 1, 4, 1, 3, 3, 2, 3, 1, 4, 1, 3, 4, 3, 4, 4, 4, 1, 2, 3, 0, 4, 1, 4, 1, 1, 3],
     [3, 1, 4, 3, 2, 3, 1, 4, 1, 1, 3, 4, 3, 4, 3, 4, 1, 2, 4, 1, 3, 0, 4, 1, 1, 3, 4],
     [3, 1, 4, 3, 1, 2, 3, 1, 3, 1, 4, 3, 4, 3, 4, 1, 2, 4, 4, 4, 1, 3, 0, 1, 3, 4, 1],
     [3, 4, 1, 1, 4, 3, 1, 1, 3, 3, 2, 4, 1, 2, 4, 3, 4, 3, 4, 4, 3, 1, 1, 0, 3, 1, 4],
     [3, 4, 1, 1, 3, 1, 4, 2, 3, 1, 3, 4, 4, 1, 2, 4, 3, 4, 3, 3, 1, 1, 4, 4, 0, 3, 1],
     [3, 4, 1, 4, 1, 1, 3, 3, 1, 2, 3, 2, 4, 4, 1, 3, 4, 3, 4, 1, 1, 4, 3, 1, 4, 0, 3],
     [3, 4, 1, 3, 1, 4, 1, 3, 2, 3, 1, 1, 2, 4, 4, 4, 3, 4, 3, 1, 4, 3, 1, 3, 1, 4, 0]]
    (by decide +kernel)

end RACatalog.S2N1
