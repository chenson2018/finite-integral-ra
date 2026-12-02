/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0160
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $160_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra160`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra160 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra160)⟩⟧ 0x1ad9350de89a4109f2135a2645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $160_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra160Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x30003000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x30000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x2003000000000, 0x330103301], [0x2000300000000,
    0x330103301], [], [], [0x2200000000, 0x220202202], [], [], [], [0x2001100000000,
    0x330303300], [], [0x2001100000000, 0x330303003], [0x2001100000000, 0x330300303], [],
    [0x2001100000000, 0x330003303], [], [0x2001100000000, 0x300303303], [0x2001100000000,
    0x30303303]],
   [[], [], [], [], [], [], [], [0x222200000000000, 0x3000030], [], [], [], [0x332000020000000,
    0x2000020], [0x220200020000000, 0x2000020], [0x302100020000000, 0x2000020],
    [0x32100020000000, 0x2000020], [], [], [0x222200010000000, 0x3000000], [], [], [], [],
    [0x222200010000000, 0x30], [], []],
   [[], [], [], [], [], [], [0x2003300000000, 0x330303303], [], [0x2003003000000, 0x330103301],
    [0x2000303000000, 0x330103301], [], [], [0x2202000000, 0x220202202], [], [], [],
    [0x2001103000000, 0x330303300], [], [0x2001101000000, 0x330303003], [0x2001101000000,
    0x330300303], [], [0x2001103000000, 0x330003303], [], [0x2001101000000, 0x300303303],
    [0x2001101000000, 0x30303303]],
   [[], [], [], [], [], [], [0x2003300000000, 0x330303303], [], [0x2003003000000, 0x330103301],
    [0x2000303000000, 0x330103301], [], [], [0x2202000000, 0x220202202], [], [], [],
    [0x2001103000000, 0x330303300], [], [0x2001101000000, 0x330303003], [0x2001101000000,
    0x330300303], [], [0x2001103000000, 0x330003303], [], [0x2001101000000, 0x300303303],
    [0x2001101000000, 0x30303303]]]

/-- The algebra $160_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra160 : Representable (ComplexAlgebra ra160) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xf2135a2645041041, 0x1ad9350de89a4109])
    ra160Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
