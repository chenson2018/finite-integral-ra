/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2996
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $2996_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2996`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2996 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2996)⟩⟧ 0x1fb7bd0b3fde47bdfe13dee6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $2996_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra2996Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x200000200], [], [], [], [], [], [0x2000000,
    0x200000200], [], [], [], [], [], [0x2000001000000, 0x400000000], [], [], [], [], [],
    [0x2000001000000, 0x400]],
   [[], [], [], [], [], [], [0x222001100000000, 0x444403333], [], [0x432004001000000,
    0x432104321], [0x222000101000000, 0x444404444], [], [], [0x220002202000000, 0x222202222],
    [0x202002202000000, 0x222202222], [0x22002202000000, 0x222202222], [], [0x222001101000000,
    0x444403330], [0x222002202000000, 0x222202202], [0x222002202000000, 0x222202022],
    [0x222002202000000, 0x222200222], [], [0x222001101000000, 0x444004444], [0x222002202000000,
    0x220202222], [0x222002202000000, 0x202202222], [0x222001101000000, 0x44404444]],
   [[], [], [], [], [], [], [], [0x222201100000000, 0x444403333], [0x222204040000000,
    0x222202222], [0x222200110000000, 0x444404444], [], [0x222002220000000, 0x222402223],
    [0x220202220000000, 0x222202222], [0x202202220000000, 0x222202222], [0x42102220000000,
    0x442404424], [], [0x222402220000000, 0x222402220], [0x222201110000000, 0x444403303],
    [0x222202220000000, 0x222202022], [0x222202220000000, 0x222200222], [], [0x442102220000000,
    0x442004424], [0x222201110000000, 0x440404444], [0x222202220000000, 0x202202222],
    [0x222201110000000, 0x44404444]],
   [[], [], [], [], [], [], [0x222401140000000, 0x404400444], [0x222201104000000, 0x404400444],
    [0x222201011000000, 0x404400333], [0x222200111000000, 0x404400444], [], [0x222002224000000,
    0x202400224], [0x220202222000000, 0x202200222], [0x202202222000000, 0x202200222],
    [0x42102222000000, 0x402400424], [], [0x432104321000000, 0x402100320], [0x222202222000000,
    0x202200202], [0x222201111000000, 0x404400033], [], [], [0x442104421000000, 0x402000421],
    [0x222204412000000, 0x400200442], [], [0x222201111000000, 0x4400444]],
   [[], [], [], [], [], [], [0x222401140000000, 0x444404044], [0x222201104000000, 0x444404044],
    [0x222204044000000, 0x222202022], [0x222200111000000, 0x444403033], [], [0x222002224000000,
    0x222402024], [0x220202222000000, 0x222202022], [0x202202222000000, 0x222202022],
    [0x42102222000000, 0x442404024], [], [0x222402224000000, 0x222402020], [0x222202222000000,
    0x222202002], [], [0x222201111000000, 0x444400033], [], [0x432104321000000, 0x432004021],
    [0x222204412000000, 0x440204042], [0x222201111000000, 0x404404044], [0x222201111000000,
    0x44404044]]]

/-- The algebra $2996_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra2996 : Representable (ComplexAlgebra ra2996) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xfe13dee6c5041041, 0x1fb7bd0b3fde47bd])
    ra2996Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
