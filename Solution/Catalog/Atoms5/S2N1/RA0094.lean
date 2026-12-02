/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0094
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $94_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra94`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra94 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra94)⟩⟧ 0x12ec150ea91244105111521745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $94_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra94Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x30001000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x40000000], [], [], [],
    [0x3000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [0x103400000000, 0x300100401], [0x103030000000, 0x300100401],
    [0x100440000000, 0x300300101], [], [0x1110000000, 0x400400303], [], [], [], [],
    [0x401110000000, 0x400400300], [], [0x401330000000, 0x100400004], [], [], [0x301110000000,
    0x400000303], [], [], [0x304140000000, 0x300103]],
   [[], [], [], [], [], [], [0x1000000000000, 0x30001000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x40000000], [], [], [],
    [0x3000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x10004000000000, 0x30301110], [], [], [0x10000003000000,
    0x10304140], [], [], [], [0x1001000000, 0x40403330], [], [], [], [0x40003001000000,
    0x40103400], [0x40001001000000, 0x40403030], [0x40003001000000, 0x40100440], [],
    [0x30001004000000, 0x30001310], [], [0x30001001000000, 0x403330], []],
   [[], [], [], [], [], [], [0x100000300000000, 0x131001004], [], [0x100000004000000,
    0x333001001], [], [], [], [], [], [0x101000000, 0x444003003], [], [0x400000103000000,
    0x411004000], [], [], [0x400000101000000, 0x444000003], [], [], [0x300000401000000,
    0x340003001], [0x300000401000000, 0x303003001], [0x300000101000000, 0x44003003]]]

/-- The algebra $94_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra94 : Representable (ComplexAlgebra ra94) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x5111521745041041, 0x12ec150ea9124410])
    ra94Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
