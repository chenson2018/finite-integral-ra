/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0232
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $232_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra232`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra232 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra232)⟩⟧ 0x10e92d0da1c24589d8104e46c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $232_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra232Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x3000000000000, 0x10002000], [], [], [], [], [], [0x4000000,
    0x10002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x300001100000000, 0x103033], [], [0x300003001000000, 0x103021],
    [0x300000401000000, 0x103021], [], [], [], [], [0x4404000000, 0x102022], [],
    [0x200001101000000, 0x403030], [0x200002104000000, 0x402004], [], [0x200002404000000,
    0x400024], [], [0x200001101000000, 0x3033], [], [], []],
   [[], [], [], [], [], [], [], [], [0x333000000000000, 0x11100020], [], [], [],
    [0x220000400000000, 0x44400020], [0x302000400000000, 0x42100020], [0x42000400000000,
    0x42100020], [], [], [0x222000100000000, 0x44400000], [], [], [], [0x213000100000000,
    0x13000030], [0x222000100000000, 0x40400030], [0x313000100000000, 0x3100030], []],
   [[], [], [], [], [], [], [0x3000130000000, 0x10002130], [0x3000104000000, 0x10002130],
    [0x3000011000000, 0x10003330], [], [], [], [0x444000000, 0x10002220], [], [], [], [],
    [0x2000424000000, 0x40002400], [0x2000111000000, 0x40003030], [0x2000421000000, 0x40000420],
    [], [], [], [0x2000111000000, 0x3330], []],
   [[], [], [], [], [], [], [0x303300000000000, 0x110102000], [], [], [], [],
    [0x203000004000000, 0x210402000], [0x200400004000000, 0x210402000], [], [0x2200004000000,
    0x440402000], [], [], [], [], [0x202200001000000, 0x440400000], [], [0x303100001000000,
    0x310003000], [], [0x302100001000000, 0x300103000], [0x302100001000000, 0x40103000]]]

/-- The algebra $232_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra232 : Representable (ComplexAlgebra ra232) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xd8104e46c5041041, 0x10e92d0da1c24589])
    ra232Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
