/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0235
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $235_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra235`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra235 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra235)⟩⟧ 0x10f92d0da1ca4589fa124e66c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $235_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra235Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x40002000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x202001100000000, 0x40403033], [], [0x302003001000000,
    0x40103021], [0x202000401000000, 0x40403021], [], [], [0x200002202000000, 0x20202022], [],
    [0x2002402000000, 0x40202022], [], [0x202001101000000, 0x40403030], [0x202002202000000,
    0x40402002], [], [0x202002402000000, 0x40400022], [], [0x202001101000000, 0x40003033], [],
    [0x302003101000000, 0x103033], []],
   [[], [], [], [], [], [], [], [0x222200100000000, 0x44400030], [0x333300010000000,
    0x11100030], [], [], [0x242000420000000, 0x42400020], [0x220200220000000, 0x22200020],
    [0x302100420000000, 0x42100020], [0x42100420000000, 0x42100020], [], [], [0x222200110000000,
    0x44400000], [], [], [], [0x313100130000000, 0x13000030], [0x222200110000000, 0x40400030],
    [0x333300110000000, 0x1100030], []],
   [[], [], [], [], [], [], [0x3000130000000, 0x10003131], [0x2000404000000, 0x40002222],
    [0x2000011000000, 0x40003333], [], [], [], [0x222000000, 0x20002222], [], [], [],
    [0x2000421000000, 0x40003420], [0x2000222000000, 0x40002202], [0x2000111000000, 0x40003033],
    [0x2000421000000, 0x40000421], [], [], [], [0x2000111000000, 0x3333], []],
   [[], [], [], [], [], [], [0x303301000000000, 0x110103000], [], [], [0x202200001000000,
    0x440403000], [], [0x202002004000000, 0x240402000], [0x200202002000000, 0x220202000], [],
    [0x2202002000000, 0x240202000], [], [], [], [], [0x202201001000000, 0x440400000], [],
    [0x303301001000000, 0x110003000], [], [0x302103001000000, 0x300103000], [0x202201001000000,
    0x40403000]]]

/-- The algebra $235_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra235 : Representable (ComplexAlgebra ra235) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xfa124e66c5041041, 0x10f92d0da1ca4589])
    ra235Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
