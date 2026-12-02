/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0035
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $35_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra35`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra35 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra35)⟩⟧ 0x10ec250fa102441051104a17c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $35_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra35Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x40000000], [], [], [],
    [0x3000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x101110000000, 0x101001], [0x103401000000, 0x103001],
    [0x103031000000, 0x103001], [0x100441000000, 0x103001], [], [0x1111000000, 0x403003], [],
    [], [], [], [0x401111000000, 0x403000], [], [], [0x404444000000, 0x400004], [],
    [0x301111000000, 0x3003], [], [], []],
   [[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x40000000], [], [], [],
    [0x3000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x10000100000000, 0x10001110], [], [0x10000001000000, 0x10003130],
    [], [], [], [], [0x101000000, 0x40003330], [], [], [], [0x40000401000000, 0x40003400],
    [0x40000101000000, 0x40003030], [0x40000401000000, 0x40000440], [], [], [],
    [0x30000101000000, 0x3330], []],
   [[], [], [], [], [], [], [0x100000000000000, 0x111101000], [], [], [], [], [], [], [],
    [0x1000000, 0x444403000], [], [], [], [], [0x400000001000000, 0x444400000], [],
    [0x300000001000000, 0x111003000], [0x300000001000000, 0x340103000], [0x300000001000000,
    0x303103000], [0x300000001000000, 0x44103000]]]

/-- The algebra $35_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra35 : Representable (ComplexAlgebra ra35) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x51104a17c5041041, 0x10ec250fa1024410])
    ra35Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
