/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0282
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $282_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra282`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra282 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra282)⟩⟧ 0x1f85ad08044445851c12c4c445041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $282_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra282Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x4000000000000, 0x400000200], [], [], [], [], [], [0x4000000,
    0x400000100], [], [], [], [], [], [0x1000002000000, 0x400000000], [], [], [], [], [],
    [0x2000001000000, 0x400]],
   [[], [], [], [], [], [], [], [], [], [0x440000000000000, 0x402100020], [], [], [],
    [0x400004000000000, 0x401200010], [0x40004000000000, 0x402100010], [], [],
    [0x110002000000000, 0x404400000], [], [], [], [0x220001000000000, 0x404000040],
    [0x210001000000000, 0x400400040], [], [0x240001000000000, 0x4400040]],
   [[], [], [], [], [], [], [], [], [0x400004000000000, 0x401200002], [0x400000400000000,
    0x402100002], [], [], [], [], [0x4400000000, 0x402100001], [], [0x100002200000000,
    0x404400000], [], [], [], [], [0x200001200000000, 0x404000004], [0x200001100000000,
    0x400400004], [], [0x200001400000000, 0x4400004]],
   [[], [], [], [], [], [], [], [0x400000000000, 0x400000000], [], [], [], [0x40000000,
    0x400000000], [], [], [], [], [], [], [], [], [], [], [], [], [0x200010000000]],
   [[], [], [], [], [], [], [0x404404040000000, 0x424402000], [0x404404004000000, 0x414402000],
    [], [0x404400044000000, 0x442102000], [], [0x404004044000000, 0x424401000],
    [0x400404044000000, 0x414401000], [], [0x4404044000000, 0x442101000], [], [], [], [],
    [0x101102022000000, 0x444400000], [], [0x204401044000000, 0x424004000], [0x204401044000000,
    0x410404000], [0x401204012000000, 0x401204000], [0x202201011000000, 0x44404000]]]

/-- The algebra $282_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra282 : Representable (ComplexAlgebra ra282) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x1c12c4c445041041, 0x1f85ad0804444585])
    ra282Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
