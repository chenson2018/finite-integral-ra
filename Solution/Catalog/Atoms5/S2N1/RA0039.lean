/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0039
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $39_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra39`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra39 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra39)⟩⟧ 0x10fc250fa10a441051124a17c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $39_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra39Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x40000000], [], [], [],
    [0x3000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x101110000000, 0x10101001], [0x103401000000, 0x40103001],
    [0x103031000000, 0x10103001], [0x100441000000, 0x40101001], [], [0x1111000000, 0x40403003],
    [], [], [], [], [0x401111000000, 0x40401000], [], [], [0x401441000000, 0x40400001], [],
    [0x301111000000, 0x10003003], [], [0x303131000000, 0x103003], []],
   [[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x40000000], [], [], [],
    [0x3000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x10000100000000, 0x10001111], [], [0x10000001000000, 0x10003131],
    [], [], [], [], [0x101000000, 0x40003333], [], [], [0x40000101000000, 0x40001110],
    [0x40000401000000, 0x40003401], [0x40000101000000, 0x40003031], [0x40000401000000,
    0x40000441], [], [], [], [0x30000101000000, 0x3333], []],
   [[], [], [], [], [], [], [0x100001000000000, 0x111101000], [], [], [0x100000001000000,
    0x144101000], [], [], [], [], [0x1001000000, 0x444403000], [], [], [], [],
    [0x400001001000000, 0x444400000], [], [0x300001001000000, 0x111003000], [0x300003001000000,
    0x340103000], [0x300003001000000, 0x303103000], [0x300001001000000, 0x44103000]]]

/-- The algebra $39_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra39 : Representable (ComplexAlgebra ra39) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x51124a17c5041041, 0x10fc250fa10a4410])
    ra39Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
