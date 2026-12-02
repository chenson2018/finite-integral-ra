/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0147
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $147_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra147`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra147 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra147)⟩⟧ 0x1ac9350de8924109f2115a26c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $147_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra147Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x10001000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x10000000], [], [], [],
    [0x2000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x2001100000000, 0x100101101], [], [0x2001001000000, 0x100101101],
    [0x2000101000000, 0x300103101], [], [], [0x2202000000, 0x200202202], [], [], [],
    [0x2001101000000, 0x100103300], [], [0x2003404000000, 0x300403004], [0x2003404000000,
    0x300400404], [], [0x2001101000000, 0x100001101], [], [], [0x2004404000000, 0x403303]],
   [[], [], [], [], [], [], [], [0x222200000000000, 0x1000010], [], [], [], [0x112000020000000,
    0x2000020], [0x220200020000000, 0x2000020], [0x102100020000000, 0x2000020],
    [0x12100020000000, 0x2000020], [], [], [0x222200010000000, 0x1000000], [], [], [], [],
    [0x222200010000000, 0x10], [], []],
   [[], [], [], [], [], [], [0x2001100000000, 0x110101100], [], [0x2001001000000, 0x110101100],
    [0x2000101000000, 0x310103100], [], [], [0x2202000000, 0x220202200], [], [], [], [], [],
    [0x2001101000000, 0x110103000], [0x2003401000000, 0x340100400], [], [0x2001101000000,
    0x110001100], [], [0x2001101000000, 0x100101100], [0x2004404000000, 0x40403300]],
   [[], [], [], [], [], [], [0x2000100000000, 0x110101101], [], [0x2000001000000, 0x110101101],
    [], [], [], [0x202000000, 0x220202202], [], [], [], [0x2000101000000, 0x110103300], [],
    [0x2000404000000, 0x340403004], [0x2000101000000, 0x440400303], [], [0x2000101000000,
    0x110001101], [], [0x2000101000000, 0x100101101], [0x2000101000000, 0x10103101]]]

/-- The algebra $147_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra147 : Representable (ComplexAlgebra ra147) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xf2115a26c5041041, 0x1ac9350de8924109])
    ra147Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
