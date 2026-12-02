/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0085
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $85_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra85`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra85 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra85)⟩⟧ 0x1aec110ee91044105111101145041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $85_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra85Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x30004000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000003000000, 0x30000000], [], [], [],
    [0x3000004000000, 0x3000], []],
   [[], [], [], [], [], [], [], [0x100000000000, 0x300000400], [], [], [], [0x10000000,
    0x400000300], [], [], [], [], [], [], [0x400030000000, 0x300000000], [], [], [], [], [],
    [0x300040000000, 0x300]],
   [[], [], [], [], [], [], [0x1000000000000, 0x30004000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000003000000, 0x30000000], [], [], [],
    [0x3000004000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [], [0x10000000000000, 0x330304440], [], [], [],
    [0x1000000000, 0x440403330], [], [], [], [0x40003000000000, 0x340103400], [0x40003000000000,
    0x340403030], [0x40003000000000, 0x430300340], [], [0x30004000000000, 0x430004310], [],
    [0x30004000000000, 0x400403330], [0x30004000000000, 0x40303340]],
   [[], [], [], [], [], [], [], [], [0x100000000000000, 0x333004404], [], [], [], [], [],
    [0x100000000, 0x444003303], [], [0x400000300000000, 0x431004300], [], [0x400000300000000,
    0x343003004], [0x400000300000000, 0x434000303], [], [], [0x300000400000000, 0x340003401],
    [0x300000400000000, 0x403003304], [0x300000400000000, 0x44003303]]]

/-- The algebra $85_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra85 : Representable (ComplexAlgebra ra85) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x5111101145041041, 0x1aec110ee9104410])
    ra85Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
