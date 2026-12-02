/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0107
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $107_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra107`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra107 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra107)⟩⟧ 0x1aec350fe912441051115a17c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $107_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra107Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x10000000], [], [], [],
    [0x3000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x101110000000, 0x100101101], [0x103401000000, 0x300103401],
    [0x101031000000, 0x100101101], [0x100141000000, 0x300103101], [], [0x1111000000,
    0x400403303], [], [], [], [], [0x401111000000, 0x100103300], [], [0x403434000000,
    0x300403004], [0x403444000000, 0x300400404], [], [0x301111000000, 0x100001101], [], [],
    [0x304444000000, 0x403303]],
   [[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x10000000], [], [], [],
    [0x3000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x10001100000000, 0x110101110], [], [0x10001001000000,
    0x110101130], [0x10000101000000, 0x310103140], [], [], [], [0x1101000000, 0x440403330], [],
    [], [], [0x40003401000000, 0x340103400], [0x40001101000000, 0x110103030], [0x40003401000000,
    0x340100440], [], [0x30001101000000, 0x110001110], [], [0x30001101000000, 0x100101130],
    [0x30004404000000, 0x40403340]],
   [[], [], [], [], [], [], [0x100000100000000, 0x111101101], [], [0x100000001000000,
    0x113101101], [], [], [], [], [], [0x101000000, 0x444403303], [], [0x400000101000000,
    0x111103300], [], [0x400000404000000, 0x343403004], [0x400000101000000, 0x444400303], [],
    [0x300000101000000, 0x111001101], [0x300000401000000, 0x340103401], [0x300000101000000,
    0x103101101], [0x300000101000000, 0x14103101]]]

/-- The algebra $107_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra107 : Representable (ComplexAlgebra ra107) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x51115a17c5041041, 0x1aec350fe9124410])
    ra107Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
