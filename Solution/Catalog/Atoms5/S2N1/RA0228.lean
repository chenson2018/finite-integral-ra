/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0228
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $228_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra228`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra228 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra228)⟩⟧ 0x10c90d0ca0c24189fb104677c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $228_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra228Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x10002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x1000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x101101110000000, 0x100011], [0x201102101000000, 0x100011],
    [0x301103011000000, 0x100011], [0x302100421000000, 0x100021], [], [0x101001111000000,
    0x100022], [0x200102111000000, 0x100022], [], [0x2204422000000, 0x100022], [],
    [0x202201111000000, 0x400030], [0x202202122000000, 0x400004], [], [], [],
    [0x101101111000000, 0x33], [], [], []],
   [[], [], [], [], [], [], [0x111100110000000, 0x1100010], [0x211100101000000, 0x1100010],
    [0x331100011000000, 0x1100010], [], [], [0x111000111000000, 0x1100020], [0x210100111000000,
    0x1100020], [0x302100421000000, 0x1100020], [0x42100421000000, 0x2100020], [], [],
    [0x222200111000000, 0x4400000], [], [], [], [0x111100111000000, 0x3000030],
    [0x212200111000000, 0x400030], [], []],
   [[], [], [], [], [], [], [0x1000010000000, 0x10001100], [0x1000001000000, 0x10002100], [],
    [], [], [], [0x11000000, 0x10002200], [], [], [], [], [], [0x2000011000000, 0x40003000],
    [0x2000021000000, 0x40000400], [], [], [], [0x1000011000000, 0x3300], []],
   [[], [], [], [], [], [], [0x1100000000000, 0x110001000], [], [], [], [], [0x1000001000000,
    0x110002000], [0x100001000000, 0x210002000], [], [], [], [], [], [], [0x2200001000000,
    0x440000000], [], [], [], [0x1100001000000, 0x300003000], [0x2100001000000, 0x40003000]]]

/-- The algebra $228_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra228 : Representable (ComplexAlgebra ra228) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xfb104677c5041041, 0x10c90d0ca0c24189])
    ra228Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
