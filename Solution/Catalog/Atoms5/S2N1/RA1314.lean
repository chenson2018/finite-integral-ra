/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1314
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1314_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1314`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1314 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1314)⟩⟧ 0x1effbd0ffbde47bdbf13def745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1314_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1314Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x30003000], [], [], [], [], [], [0x1000000,
    0x30003000], [], [], [], [], [], [], [0x2000001000000, 0x30000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [0x223103300000000, 0x333103331], [0x332103020000000,
    0x332103321], [0x332100320000000, 0x332103321], [], [0x333001110000000, 0x332303323],
    [0x330301110000000, 0x333303333], [0x303301110000000, 0x332303323], [0x33301110000000,
    0x332303323], [], [0x222201110000000, 0x333303330], [0x223201110000000, 0x333303303],
    [0x222201110000000, 0x333303033], [0x222201110000000, 0x333300333], [], [0x222201110000000,
    0x333003333], [0x223201110000000, 0x330303333], [0x222201110000000, 0x303303333],
    [0x222201110000000, 0x33303333]],
   [[], [], [], [], [], [], [0x330303320000000, 0x332303323], [0x220103303000000, 0x333103331],
    [0x330103023000000, 0x332103321], [0x330100323000000, 0x332103321], [], [0x330001113000000,
    0x332303323], [], [0x300301111000000, 0x332303323], [0x30301111000000, 0x332303323], [],
    [0x220201113000000, 0x333303330], [0x220201111000000, 0x333303303], [0x220201111000000,
    0x333303033], [0x220201111000000, 0x333300333], [], [0x220201113000000, 0x333003333],
    [0x220201111000000, 0x330303333], [0x220201111000000, 0x303303333], [0x220201111000000,
    0x33303333]],
   [[], [], [], [], [], [], [0x332303320000000, 0x332303323], [0x223103303000000, 0x333103331],
    [0x332103023000000, 0x332103321], [0x332100323000000, 0x332103321], [], [0x333001113000000,
    0x332303323], [0x330301111000000, 0x333303333], [0x303301111000000, 0x332303323],
    [0x33301111000000, 0x332303323], [], [0x222201113000000, 0x333303330], [0x223201111000000,
    0x333303303], [0x222201111000000, 0x333303033], [0x222201111000000, 0x333300333], [],
    [0x222201113000000, 0x333003333], [0x223201111000000, 0x330303333], [0x222201111000000,
    0x303303333], [0x222201111000000, 0x33303333]],
   [[], [], [], [], [], [], [0x332303320000000, 0x332303323], [0x223103303000000, 0x333103331],
    [0x332103023000000, 0x332103321], [0x332100323000000, 0x332103321], [], [0x333001113000000,
    0x332303323], [0x330301111000000, 0x333303333], [0x303301111000000, 0x332303323],
    [0x33301111000000, 0x332303323], [], [0x222201113000000, 0x333303330], [0x223201111000000,
    0x333303303], [0x222201111000000, 0x333303033], [0x222201111000000, 0x333300333], [],
    [0x222201113000000, 0x333003333], [0x223201111000000, 0x330303333], [0x222201111000000,
    0x303303333], [0x222201111000000, 0x33303333]]]

/-- The algebra $1314_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1314 : Representable (ComplexAlgebra ra1314) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xbf13def745041041, 0x1effbd0ffbde47bd])
    ra1314Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
