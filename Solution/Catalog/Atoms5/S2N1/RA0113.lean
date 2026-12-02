/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0113
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $113_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra113`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra113 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra113)⟩⟧ 0x12fc350fa91a441051135a17c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $113_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra113Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x10000000], [], [], [],
    [0x3000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x101110000000, 0x110101101], [0x103401000000, 0x340103401],
    [0x101031000000, 0x110101101], [0x100141000000, 0x110101101], [], [0x1111000000,
    0x440403303], [], [], [], [], [0x401111000000, 0x110101100], [], [0x401131000000,
    0x110101001], [0x401141000000, 0x110100101], [], [0x301111000000, 0x110001101], [],
    [0x301131000000, 0x100101101], [0x301141000000, 0x10101101]],
   [[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x10000000], [], [], [],
    [0x3000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x10001100000000, 0x10101111], [], [0x10001001000000, 0x10101131],
    [0x10000101000000, 0x10101141], [], [], [], [0x1101000000, 0x40403333], [], [],
    [0x40001101000000, 0x10101110], [0x40003401000000, 0x40103401], [0x40001101000000,
    0x10101031], [0x40001101000000, 0x10100141], [], [0x30001101000000, 0x10001111], [],
    [0x30001101000000, 0x101131], []],
   [[], [], [], [], [], [], [0x100001100000000, 0x111101001], [], [0x100001001000000,
    0x113101001], [0x100000101000000, 0x114101001], [], [], [], [], [0x1101000000, 0x444403003],
    [], [0x400001101000000, 0x111101000], [], [], [0x400001101000000, 0x114100001], [],
    [0x300001101000000, 0x111001001], [0x300003401000000, 0x340103001], [0x300001101000000,
    0x103101001], [0x300001101000000, 0x14101001]]]

/-- The algebra $113_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra113 : Representable (ComplexAlgebra ra113) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x51135a17c5041041, 0x12fc350fa91a4410])
    ra113Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
