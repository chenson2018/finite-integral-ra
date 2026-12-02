/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0120
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $120_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra120`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra120 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra120)⟩⟧ 0x1afc350fe91a441051135a1745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $120_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra120Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x30003000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x30000000], [], [], [],
    [0x3000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [0x103400000000, 0x340103401], [0x103030000000, 0x330103301],
    [0x100340000000, 0x330103301], [], [0x1110000000, 0x440403303], [], [], [], [],
    [0x401110000000, 0x330303300], [], [0x401130000000, 0x330303003], [0x401140000000,
    0x330300303], [], [0x301110000000, 0x330003303], [], [0x301130000000, 0x300303303],
    [0x301140000000, 0x30303303]],
   [[], [], [], [], [], [], [0x1000000000000, 0x30003000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x30000000], [], [], [],
    [0x3000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x10003300000000, 0x330303313], [], [0x10003003000000,
    0x330103331], [0x10000303000000, 0x330103341], [], [], [], [0x1101000000, 0x440403333], [],
    [], [0x40001103000000, 0x330303310], [0x40003401000000, 0x340103401], [0x40001101000000,
    0x330303033], [0x40001101000000, 0x330300343], [], [0x30001103000000, 0x330003313], [],
    [0x30001101000000, 0x300303333], [0x30001101000000, 0x30303343]],
   [[], [], [], [], [], [], [0x100003300000000, 0x331303303], [], [0x100003003000000,
    0x333103301], [0x100000303000000, 0x334103301], [], [], [], [], [0x1101000000, 0x444403303],
    [], [0x400001103000000, 0x331303300], [], [0x400001101000000, 0x333303003],
    [0x400001101000000, 0x334300303], [], [0x300001103000000, 0x331003303], [0x300003401000000,
    0x340103401], [0x300001101000000, 0x303303303], [0x300001101000000, 0x34303303]]]

/-- The algebra $120_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra120 : Representable (ComplexAlgebra ra120) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x51135a1745041041, 0x1afc350fe91a4410])
    ra120Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
