/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1077
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1077_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1077`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1077 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1077)⟩⟧ 0x1efebd0ffb5e46b45d13ded745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1077_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1077Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x30003000], [], [], [], [], [], [0x1000000,
    0x30003000], [], [], [], [], [], [], [0x3000001000000, 0x30000000], [], [], [],
    [0x3000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [0x110103300000000, 0x332303323], [0x110103030000000,
    0x333303333], [0x110100330000000, 0x333303333], [], [0x220001110000000, 0x333303333], [],
    [0x200201110000000, 0x333303333], [0x20201110000000, 0x333303333], [], [0x330301110000000,
    0x333303330], [0x330301120000000, 0x332303303], [0x330301110000000, 0x333303033],
    [0x330301110000000, 0x333300333], [], [0x330301110000000, 0x333003333], [0x330301120000000,
    0x330303323], [0x330301110000000, 0x303303333], [0x330301110000000, 0x33303333]],
   [[], [], [], [], [], [], [0x1003300000000, 0x330303303], [], [0x1003003000000, 0x330303303],
    [0x1000303000000, 0x330303303], [], [], [0x1101000000, 0x330303303], [], [], [],
    [0x3001103000000, 0x330303300], [], [0x3001101000000, 0x330303003], [0x3001101000000,
    0x330300303], [], [0x3001103000000, 0x330003303], [], [0x3001101000000, 0x300303303],
    [0x3001101000000, 0x30303303]],
   [[], [], [], [], [], [], [0x110303330000000, 0x333303333], [0x110103303000000, 0x332303323],
    [0x110103033000000, 0x333303333], [0x110100333000000, 0x333303333], [], [0x220001113000000,
    0x333303333], [], [0x200201111000000, 0x333303333], [0x20201111000000, 0x333303333], [],
    [0x330301113000000, 0x333303330], [0x330301121000000, 0x332303303], [0x330301111000000,
    0x333303033], [0x330301111000000, 0x333300333], [], [0x330301113000000, 0x333003333],
    [0x330301121000000, 0x330303323], [0x330301111000000, 0x303303333], [0x330301111000000,
    0x33303333]],
   [[], [], [], [], [], [], [0x110303330000000, 0x333303333], [0x110103303000000, 0x332303323],
    [0x110103033000000, 0x333303333], [0x110100333000000, 0x333303333], [], [0x220001113000000,
    0x333303333], [], [0x200201111000000, 0x333303333], [0x20201111000000, 0x333303333], [],
    [0x330301113000000, 0x333303330], [0x330301121000000, 0x332303303], [0x330301111000000,
    0x333303033], [0x330301111000000, 0x333300333], [], [0x330301113000000, 0x333003333],
    [0x330301121000000, 0x330303323], [0x330301111000000, 0x303303333], [0x330301111000000,
    0x33303333]]]

/-- The algebra $1077_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1077 : Representable (ComplexAlgebra ra1077) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x5d13ded745041041, 0x1efebd0ffb5e46b4])
    ra1077Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
