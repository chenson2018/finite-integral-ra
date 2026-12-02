/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0125
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $125_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra125`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra125 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra125)⟩⟧ 0x1ac9110ce8904109f211102045041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $125_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra125Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x30004000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000003000000, 0x30000000], [], [], [],
    [0x2000004000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [], [], [], [], [0x0, 0x200000200], [], [], [], [], [],
    [0x2000000000000, 0x300000000], [], [], [], [], [], [0x2000000000000, 0x300]],
   [[], [], [], [], [], [], [], [0x222200000000000, 0x3000040], [], [], [], [0x432000020000000,
    0x2000020], [0x220200020000000, 0x2000020], [0x302400020000000, 0x2000020],
    [0x32300020000000, 0x2000020], [], [], [0x222200030000000, 0x3000000], [], [], [], [],
    [0x222200040000000, 0x30], [], []],
   [[], [], [], [], [], [], [], [], [], [0x2000000000000, 0x330304400], [], [], [0x2000000000,
    0x220202200], [], [], [], [], [], [0x2003000000000, 0x340403000], [0x2003000000000,
    0x430300300], [], [0x2004000000000, 0x430004300], [], [0x2004000000000, 0x400403300],
    [0x2004000000000, 0x40303300]],
   [[], [], [], [], [], [], [], [], [0x2000000000000, 0x330004404], [], [], [], [0x200000000,
    0x220002202], [], [], [], [0x2000300000000, 0x430004300], [], [0x2000300000000,
    0x340003004], [0x2000300000000, 0x430000303], [], [], [], [0x2000400000000, 0x400003304],
    [0x2000400000000, 0x40003303]]]

/-- The algebra $125_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra125 : Representable (ComplexAlgebra ra125) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xf211102045041041, 0x1ac9110ce8904109])
    ra125Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
