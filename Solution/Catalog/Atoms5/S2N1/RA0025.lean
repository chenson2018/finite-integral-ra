/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0025
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $25_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra25`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra25 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra25)⟩⟧ 0x10ec050ea102441051104217c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $25_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra25Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x40000000], [], [], [],
    [0x3000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x101110000000, 0x100001], [0x103401000000, 0x100001],
    [0x103031000000, 0x100001], [0x100441000000, 0x100001], [], [0x1111000000, 0x400003], [],
    [], [], [], [0x401111000000, 0x400000], [], [], [], [], [0x301111000000, 0x3], [], [], []],
   [[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x40000000], [], [], [],
    [0x3000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x10000000000000, 0x10001110], [], [], [], [], [], [], [0x1000000,
    0x40003330], [], [], [], [0x40000001000000, 0x40003400], [0x40000001000000, 0x40003030],
    [0x40000001000000, 0x40000440], [], [], [], [0x30000001000000, 0x3330], []],
   [[], [], [], [], [], [], [0x100000000000000, 0x111001000], [], [], [], [], [], [], [],
    [0x1000000, 0x444003000], [], [], [], [], [0x400000001000000, 0x444000000], [], [],
    [0x300000001000000, 0x340003000], [0x300000001000000, 0x303003000], [0x300000001000000,
    0x44003000]]]

/-- The algebra $25_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra25 : Representable (ComplexAlgebra ra25) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x51104217c5041041, 0x10ec050ea1024410])
    ra25Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
