/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0134
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $134_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra134`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra134 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra134)⟩⟧ 0x12c9150ca8924109f211522645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $134_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra134Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x30001000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x2003000000000, 0x300100401], [0x2000400000000,
    0x300300101], [], [], [0x2200000000, 0x200200202], [], [], [], [0x2001100000000,
    0x400400300], [], [0x2001300000000, 0x100400004], [], [], [0x2001100000000, 0x400000303],
    [], [], [0x2004100000000, 0x300103]],
   [[], [], [], [], [], [], [], [0x222200000000000, 0x3000010], [], [], [], [0x412000020000000,
    0x2000020], [0x220200020000000, 0x2000020], [0x302100020000000, 0x2000020],
    [0x42100020000000, 0x2000020], [], [], [0x222200010000000, 0x4000000], [], [], [], [],
    [0x222200010000000, 0x30], [], []],
   [[], [], [], [], [], [], [0x2004000000000, 0x30301100], [], [], [0x2000003000000,
    0x10304100], [], [], [0x2002000000, 0x20202200], [], [], [], [], [], [0x2001001000000,
    0x40403000], [0x2003001000000, 0x40100400], [], [0x2001004000000, 0x30001300], [],
    [0x2001001000000, 0x403300], []],
   [[], [], [], [], [], [], [0x2000300000000, 0x130001004], [], [0x2000004000000, 0x330001001],
    [], [], [], [0x202000000, 0x220002002], [], [], [], [0x2000103000000, 0x410004000], [], [],
    [0x2000101000000, 0x440000003], [], [], [], [0x2000401000000, 0x300003001],
    [0x2000101000000, 0x40003003]]]

/-- The algebra $134_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra134 : Representable (ComplexAlgebra ra134) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xf211522645041041, 0x12c9150ca8924109])
    ra134Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
