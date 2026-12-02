/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0190
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $190_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra190`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra190 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra190)⟩⟧ 0x61a35019a1a422011135a17c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $190_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra190Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x30004000], [], [], [], [], [], [], [0x3000001000000, 0x10000000], [], [], [],
    [0x4000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x101110000000, 0x110101101], [0x104301000000, 0x430104301],
    [0x101041000000, 0x110101101], [0x100131000000, 0x110101101], [], [0x1111000000,
    0x330304404], [], [], [], [], [0x301111000000, 0x110101100], [], [0x301141000000,
    0x110101001], [0x301131000000, 0x110100101], [], [0x401111000000, 0x110001101], [],
    [0x401141000000, 0x100101101], [0x401131000000, 0x10101101]],
   [[], [], [], [], [], [], [0x0, 0x100000100], [], [], [], [], [], [], [], [], [], [], [],
    [0x1000000, 0x100000000], [], [], [], [], [], [0x1000000, 0x100]],
   [[], [], [], [], [], [], [0x100001100000000, 0x1100001], [], [0x100001001000000, 0x4100001],
    [0x100000101000000, 0x3100001], [], [], [], [], [0x1101000000, 0x3300004], [],
    [0x300001101000000, 0x1100000], [], [], [], [], [0x400001101000000, 0x1000001],
    [0x400004301000000, 0x100001], [], []],
   [[], [], [], [], [], [], [0x10001100000000, 0x100011], [], [0x10001001000000, 0x100041],
    [0x10000101000000, 0x100031], [], [], [], [0x1101000000, 0x300044], [], [],
    [0x30001101000000, 0x100010], [0x30004301000000, 0x100001], [], [], [], [0x40001101000000,
    0x11], [], [], []]]

/-- The algebra $190_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra190 : Representable (ComplexAlgebra ra190) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x11135a17c5041041, 0x61a35019a1a4220])
    ra190Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
