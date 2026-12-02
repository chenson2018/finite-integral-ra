/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1254
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1254_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1254`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1254 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1254)⟩⟧ 0x1edfbd0ffade43bdfe13dee6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1254_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1254Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x20002000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x222001100000000, 0x444403333], [], [0x344001001000000,
    0x344403444], [0x344000101000000, 0x344403444], [], [], [0x220002202000000, 0x222202222],
    [0x202002202000000, 0x222202222], [0x22003202000000, 0x322203222], [], [0x222001101000000,
    0x444403330], [0x222002202000000, 0x222203303], [0x344001101000000, 0x344403044],
    [0x344001101000000, 0x344400444], [], [0x222001101000000, 0x444003333], [0x222002202000000,
    0x220202222], [0x444001101000000, 0x404403343], [0x444001101000000, 0x44403333]],
   [[], [], [], [], [], [], [], [0x222201100000000, 0x404403333], [0x444301010000000,
    0x404304443], [0x444300110000000, 0x404304443], [], [0x222002220000000, 0x202302223],
    [0x220202220000000, 0x202202222], [0x202202220000000, 0x202202222], [0x22203220000000,
    0x302203222], [], [0x444401130000000, 0x404404440], [0x222201110000000, 0x404403303],
    [0x444301110000000, 0x404304043], [0x444301110000000, 0x404300443], [], [0x444401130000000,
    0x404004444], [0x222201110000000, 0x400403333], [], [0x444401110000000, 0x4403333]],
   [[], [], [], [], [], [], [0x444401130000000, 0x444404404], [0x222203303000000, 0x222202202],
    [0x222201011000000, 0x444403303], [0x444300111000000, 0x444304403], [], [0x222002223000000,
    0x222302203], [0x220202222000000, 0x222202202], [0x202202222000000, 0x222202202],
    [0x22203222000000, 0x322203202], [], [0x342103421000000, 0x342103400], [],
    [0x222201111000000, 0x444403003], [0x444301111000000, 0x444300403], [], [0x444401131000000,
    0x444004404], [0x222202222000000, 0x220202202], [0x222201111000000, 0x404403303],
    [0x444401111000000, 0x44403303]],
   [[], [], [], [], [], [], [0x44401130000000, 0x444404444], [0x22203303000000, 0x222202222],
    [0x44301011000000, 0x444304443], [0x22200111000000, 0x444403333], [], [0x22002223000000,
    0x222302223], [0x20202222000000, 0x222202222], [0x2202222000000, 0x222202222], [], [],
    [0x44401131000000, 0x444404440], [0x22202222000000, 0x222203303], [0x44301111000000,
    0x444304043], [0x22201111000000, 0x444400333], [], [0x42103421000000, 0x342003421],
    [0x22202222000000, 0x220202222], [0x44401111000000, 0x404403343], [0x22201111000000,
    0x44403333]]]

/-- The algebra $1254_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1254 : Representable (ComplexAlgebra ra1254) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xfe13dee6c5041041, 0x1edfbd0ffade43bd])
    ra1254Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
