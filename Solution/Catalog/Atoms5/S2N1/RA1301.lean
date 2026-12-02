/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1301
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1301_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1301`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1301 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1301)⟩⟧ 0x1effbd0ffbde47bdbe13dee645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1301_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1301Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x30003000], [], [], [], [], [], [0x2000000,
    0x30003000], [], [], [], [], [], [], [0x2000001000000, 0x30000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x222003000000000, 0x333303333], [0x222000300000000,
    0x333303333], [], [], [0x330002200000000, 0x333303333], [0x303002200000000, 0x333303333],
    [0x33002200000000, 0x333303333], [], [0x222001100000000, 0x333303330], [0x223001100000000,
    0x333303303], [0x222001100000000, 0x333303033], [0x222001100000000, 0x333300333], [],
    [0x222001100000000, 0x333003333], [0x223001100000000, 0x330303333], [0x222001100000000,
    0x303303333], [0x222001100000000, 0x33303333]],
   [[], [], [], [], [], [], [], [0x220203300000000, 0x333303333], [0x220203030000000,
    0x333303333], [0x220200330000000, 0x333303333], [], [0x330002220000000, 0x333303333], [],
    [0x300102220000000, 0x333303333], [0x30102220000000, 0x333303333], [], [0x330301120000000,
    0x333303330], [0x220201110000000, 0x333303303], [0x220201110000000, 0x333303033],
    [0x220201110000000, 0x333300333], [], [0x330301120000000, 0x333003333], [0x220201110000000,
    0x330303333], [0x220201110000000, 0x303303333], [0x220201110000000, 0x33303333]],
   [[], [], [], [], [], [], [0x222303330000000, 0x333303333], [0x223203303000000, 0x333303333],
    [0x222203033000000, 0x333303333], [0x222200333000000, 0x333303333], [], [0x333002223000000,
    0x333303333], [0x330302232000000, 0x333303333], [0x303102222000000, 0x333303333],
    [0x33102222000000, 0x333303333], [], [0x332301123000000, 0x333303330], [0x333201112000000,
    0x333303303], [0x222201111000000, 0x333303033], [0x222201111000000, 0x333300333], [],
    [0x332301123000000, 0x333003333], [0x333201112000000, 0x330303333], [0x222201111000000,
    0x303303333], [0x222201111000000, 0x33303333]],
   [[], [], [], [], [], [], [0x222303330000000, 0x333303333], [0x223203303000000, 0x333303333],
    [0x222203033000000, 0x333303333], [0x222200333000000, 0x333303333], [], [0x333002223000000,
    0x333303333], [0x330302232000000, 0x333303333], [0x303102222000000, 0x333303333],
    [0x33102222000000, 0x333303333], [], [0x332301123000000, 0x333303330], [0x333201112000000,
    0x333303303], [0x222201111000000, 0x333303033], [0x222201111000000, 0x333300333], [],
    [0x332301123000000, 0x333003333], [0x333201112000000, 0x330303333], [0x222201111000000,
    0x303303333], [0x222201111000000, 0x33303333]]]

/-- The algebra $1301_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1301 : Representable (ComplexAlgebra ra1301) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xbe13dee645041041, 0x1effbd0ffbde47bd])
    ra1301Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
