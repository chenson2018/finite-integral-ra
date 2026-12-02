/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1295
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1295_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1295`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1295 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1295)⟩⟧ 0x16ffbd0fbbde47bdfe13dee645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1295_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1295Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x20002000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x222003000000000, 0x222202222], [0x222000400000000,
    0x222202222], [], [], [0x220002200000000, 0x222202222], [0x202002200000000, 0x222202222],
    [0x22002200000000, 0x222202222], [], [0x222001100000000, 0x444403330], [0x222001100000000,
    0x444403303], [0x222002200000000, 0x222202022], [0x222001100000000, 0x444400444], [],
    [0x222001100000000, 0x333003333], [0x222001100000000, 0x330303333], [0x222001100000000,
    0x303303333], [0x222002200000000, 0x22202222]],
   [[], [], [], [], [], [], [], [0x222203300000000, 0x222202222], [0x222203030000000,
    0x222202222], [0x222200440000000, 0x222202222], [], [0x222002220000000, 0x222302223],
    [0x220202220000000, 0x222202222], [0x302102220000000, 0x332203322], [0x42102220000000,
    0x342203422], [], [0x222401120000000, 0x444404440], [0x222201110000000, 0x444403303],
    [0x222202220000000, 0x222202022], [0x222201110000000, 0x444400444], [], [0x222301120000000,
    0x333003333], [0x222201110000000, 0x330303333], [0x222201110000000, 0x303303333],
    [0x222202220000000, 0x22202222]],
   [[], [], [], [], [], [], [0x222303330000000, 0x22302223], [0x222203303000000, 0x22202222],
    [0x222203033000000, 0x22202222], [0x222200444000000, 0x22202222], [], [0x222002223000000,
    0x22302223], [0x220202222000000, 0x22202222], [0x302102222000000, 0x32203322],
    [0x42102222000000, 0x42203422], [], [0x222401124000000, 0x44404440], [0x222201112000000,
    0x44403303], [0x222201111000000, 0x44403033], [0x222201111000000, 0x44400444], [],
    [0x222301123000000, 0x33003333], [0x222201112000000, 0x30303333], [0x222201111000000,
    0x3303333], []],
   [[], [], [], [], [], [], [0x222303330000000, 0x222302023], [0x222203303000000, 0x222202022],
    [0x222203033000000, 0x222202022], [0x222200444000000, 0x222202022], [], [0x222002223000000,
    0x222302023], [0x220202222000000, 0x222202022], [0x302102222000000, 0x332203022],
    [0x42102222000000, 0x342203022], [], [0x222401124000000, 0x444404040], [0x222201112000000,
    0x444403003], [], [0x222201111000000, 0x444400033], [], [0x222301123000000, 0x333003033],
    [0x222201112000000, 0x330303033], [0x222201111000000, 0x303303033], [0x222201111000000,
    0x44403033]]]

/-- The algebra $1295_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1295 : Representable (ComplexAlgebra ra1295) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xfe13dee645041041, 0x16ffbd0fbbde47bd])
    ra1295Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
