/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0284
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $284_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra284`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra284 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra284)⟩⟧ 0x1f85ad08044445853e12c4e4c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $284_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra284Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x400000200], [], [], [], [], [], [0x2000000,
    0x400000100], [], [], [], [], [], [0x1000002000000, 0x400000000], [], [], [], [], [],
    [0x2000001000000, 0x400]],
   [[], [], [], [], [], [], [0x222001000000000, 0x404400020], [], [], [0x242000001000000,
    0x404400020], [], [], [0x110002002000000, 0x404400010], [0x401004002000000, 0x401200010],
    [0x41002002000000, 0x404400010], [], [], [0x111002002000000, 0x404400000], [], [], [],
    [0x222001001000000, 0x404000040], [0x111002002000000, 0x400400040], [], [0x242001001000000,
    0x4400040]],
   [[], [], [], [], [], [], [], [0x200201100000000, 0x404400002], [0x400204010000000,
    0x401200002], [0x200200410000000, 0x404400002], [], [0x100002220000000, 0x404400001], [],
    [], [0x102420000000, 0x404400001], [], [0x100102220000000, 0x404400000], [], [], [], [],
    [0x100102220000000, 0x404000004], [0x200201110000000, 0x400400004], [], [0x200201410000000,
    0x4400004]],
   [[], [], [], [], [], [], [], [0x200000000000, 0x400000000], [], [], [], [0x20000000,
    0x400000000], [], [], [], [], [], [], [], [], [], [], [], [], [0x200010000000]],
   [[], [], [], [], [], [], [0x202401040000000, 0x424402000], [0x204201004000000, 0x414402000],
    [], [0x202200011000000, 0x444402000], [], [0x104002024000000, 0x424401000],
    [0x100402042000000, 0x414401000], [], [0x1102022000000, 0x444401000], [], [], [], [],
    [0x101102022000000, 0x444400000], [], [0x402104021000000, 0x422004000], [0x401204012000000,
    0x410204000], [0x401204012000000, 0x401204000], [0x202201011000000, 0x44404000]]]

/-- The algebra $284_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra284 : Representable (ComplexAlgebra ra284) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x3e12c4e4c5041041, 0x1f85ad0804444585])
    ra284Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
