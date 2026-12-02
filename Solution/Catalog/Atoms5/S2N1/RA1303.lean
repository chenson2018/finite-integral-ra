/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1303
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1303_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1303`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1303 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1303)⟩⟧ 0x1effbd0ffbde47bdfe13dee645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1303_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1303Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x20002000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x30000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x222003000000000, 0x222202222], [0x222000300000000,
    0x222202222], [], [], [0x220002200000000, 0x222202222], [0x202002200000000, 0x222202222],
    [0x22002200000000, 0x222202222], [], [0x222001100000000, 0x333303330], [0x222001100000000,
    0x333303303], [0x222001100000000, 0x333303033], [0x222001100000000, 0x333300333], [],
    [0x222001100000000, 0x333003333], [0x222001100000000, 0x330303333], [0x222001100000000,
    0x303303333], [0x222001100000000, 0x33303333]],
   [[], [], [], [], [], [], [], [0x222203300000000, 0x222202222], [0x222203030000000,
    0x222202222], [0x222200330000000, 0x222202222], [], [0x222002220000000, 0x222302223],
    [0x220202220000000, 0x222202222], [0x302102220000000, 0x332203322], [0x32102220000000,
    0x332203322], [], [0x222301120000000, 0x333303330], [0x222201110000000, 0x333303303],
    [0x222201110000000, 0x333303033], [0x222201110000000, 0x333300333], [], [0x222301120000000,
    0x333003333], [0x222201110000000, 0x330303333], [0x222201110000000, 0x303303333],
    [0x222201110000000, 0x33303333]],
   [[], [], [], [], [], [], [0x222303330000000, 0x222302223], [0x222203303000000, 0x222202222],
    [0x222203033000000, 0x222202222], [0x222200333000000, 0x222202222], [], [0x222002223000000,
    0x222302223], [0x220202222000000, 0x222202222], [0x302102222000000, 0x332203322],
    [0x32102222000000, 0x332203322], [], [0x222301123000000, 0x333303330], [0x222201112000000,
    0x333303303], [0x222201111000000, 0x333303033], [0x222201111000000, 0x333300333], [],
    [0x222301123000000, 0x333003333], [0x222201112000000, 0x330303333], [0x222201111000000,
    0x303303333], [0x222201111000000, 0x33303333]],
   [[], [], [], [], [], [], [0x222303330000000, 0x222302223], [0x222203303000000, 0x222202222],
    [0x222203033000000, 0x222202222], [0x222200333000000, 0x222202222], [], [0x222002223000000,
    0x222302223], [0x220202222000000, 0x222202222], [0x302102222000000, 0x332203322],
    [0x32102222000000, 0x332203322], [], [0x222301123000000, 0x333303330], [0x222201112000000,
    0x333303303], [0x222201111000000, 0x333303033], [0x222201111000000, 0x333300333], [],
    [0x222301123000000, 0x333003333], [0x222201112000000, 0x330303333], [0x222201111000000,
    0x303303333], [0x222201111000000, 0x33303333]]]

/-- The algebra $1303_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1303 : Representable (ComplexAlgebra ra1303) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xfe13dee645041041, 0x1effbd0ffbde47bd])
    ra1303Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
