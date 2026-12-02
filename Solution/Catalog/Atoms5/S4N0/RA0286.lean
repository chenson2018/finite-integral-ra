/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0286
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $286_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra286`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra286 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra286)⟩⟧ 0x1f85ad08044445857f12c4f5c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $286_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra286Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x400000200], [], [], [], [], [], [0x1000000,
    0x400000100], [], [], [], [], [], [0x1000002000000, 0x400000000], [], [], [], [], [],
    [0x2000001000000, 0x400]],
   [[], [], [], [], [], [], [0x221201010000000, 0x402100020], [0x212101001000000, 0x402100020],
    [], [0x142200011000000, 0x402100020], [], [0x222001011000000, 0x402100010],
    [0x210201011000000, 0x402100010], [0x401204012000000, 0x401200010], [0x42201011000000,
    0x402100010], [], [], [0x111102022000000, 0x404400000], [], [], [], [0x222201011000000,
    0x401000040], [0x212201011000000, 0x400100040], [], [0x242201011000000, 0x2100040]],
   [[], [], [], [], [], [], [0x201201210000000, 0x402100002], [0x202101101000000, 0x402100002],
    [0x401204012000000, 0x401200002], [0x102200411000000, 0x402100002], [], [0x202001211000000,
    0x402100001], [0x200201111000000, 0x402100001], [], [0x2201411000000, 0x402100001], [],
    [0x101102222000000, 0x404400000], [], [], [], [], [0x202201211000000, 0x401000004],
    [0x202201111000000, 0x400100004], [], [0x202201411000000, 0x2100004]],
   [[], [], [], [], [], [], [], [0x100000000000, 0x400000000], [], [], [], [0x10000000,
    0x400000000], [], [], [], [], [], [], [], [], [], [], [], [], [0x200010000000]],
   [[], [], [], [], [], [], [0x201201010000000, 0x422102000], [0x202101001000000, 0x412102000],
    [], [0x102200011000000, 0x442102000], [], [0x202001011000000, 0x422101000],
    [0x200201011000000, 0x412101000], [], [0x2201011000000, 0x442101000], [], [], [], [],
    [0x101102022000000, 0x444400000], [], [0x202201011000000, 0x421004000], [0x202201011000000,
    0x410104000], [0x401204012000000, 0x401204000], [0x202201011000000, 0x42104000]]]

/-- The algebra $286_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra286 : Representable (ComplexAlgebra ra286) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x7f12c4f5c5041041, 0x1f85ad0804444585])
    ra286Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
