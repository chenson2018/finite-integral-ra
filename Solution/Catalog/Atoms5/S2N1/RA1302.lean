/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1302
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1302_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1302`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1302 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1302)⟩⟧ 0x1effbd0ffbde47bdbe13dee6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1302_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1302Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x30003000], [], [], [], [], [], [0x2000000,
    0x30003000], [], [], [], [], [], [], [0x2000001000000, 0x30000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x222001100000000, 0x333303333], [], [0x222001001000000,
    0x333303333], [0x222000101000000, 0x333303333], [], [], [0x110002202000000, 0x333303333],
    [0x101002202000000, 0x333303333], [0x11002202000000, 0x333303333], [], [0x222001101000000,
    0x333303330], [0x111002202000000, 0x333303303], [0x222001101000000, 0x333303033],
    [0x222001101000000, 0x333300333], [], [0x222001101000000, 0x333003333], [0x111002202000000,
    0x330303333], [0x222001101000000, 0x303303333], [0x222001101000000, 0x33303333]],
   [[], [], [], [], [], [], [], [0x220201100000000, 0x333303333], [0x220201010000000,
    0x333303333], [0x220200110000000, 0x333303333], [], [0x110002220000000, 0x333303333], [],
    [0x100102220000000, 0x333303333], [0x10102220000000, 0x333303333], [], [0x110102220000000,
    0x333303330], [0x220201110000000, 0x333303303], [0x220201110000000, 0x333303033],
    [0x220201110000000, 0x333300333], [], [0x110102220000000, 0x333003333], [0x220201110000000,
    0x330303333], [0x220201110000000, 0x303303333], [0x220201110000000, 0x33303333]],
   [[], [], [], [], [], [], [0x222301130000000, 0x333303333], [0x223201103000000, 0x333303333],
    [0x222201011000000, 0x333303333], [0x222200111000000, 0x333303333], [], [0x113002223000000,
    0x333303333], [0x110302232000000, 0x333303333], [0x101102222000000, 0x333303333],
    [0x11102222000000, 0x333303333], [], [0x332103321000000, 0x332103320], [0x331203312000000,
    0x331203302], [0x222201111000000, 0x333303033], [0x222201111000000, 0x333300333], [],
    [0x332103321000000, 0x332003321], [0x331203312000000, 0x330203312], [0x222201111000000,
    0x303303333], [0x222201111000000, 0x33303333]],
   [[], [], [], [], [], [], [0x222301130000000, 0x333303333], [0x223201103000000, 0x333303333],
    [0x222201011000000, 0x333303333], [0x222200111000000, 0x333303333], [], [0x113002223000000,
    0x333303333], [0x110302232000000, 0x333303333], [0x101102222000000, 0x333303333],
    [0x11102222000000, 0x333303333], [], [0x332103321000000, 0x332103320], [0x331203312000000,
    0x331203302], [0x222201111000000, 0x333303033], [0x222201111000000, 0x333300333], [],
    [0x332103321000000, 0x332003321], [0x331203312000000, 0x330203312], [0x222201111000000,
    0x303303333], [0x222201111000000, 0x33303333]]]

/-- The algebra $1302_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1302 : Representable (ComplexAlgebra ra1302) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xbe13dee6c5041041, 0x1effbd0ffbde47bd])
    ra1302Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
