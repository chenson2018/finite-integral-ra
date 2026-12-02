/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0188
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $188_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra188`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra188 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra188)⟩⟧ 0x1efe310ffb18463073131831c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $188_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra188Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x30003000], [], [], [], [], [], [0x1000000,
    0x30003000], [], [], [], [], [], [], [0x3000003000000, 0x30000000], [], [], [],
    [0x3000003000000, 0x3000], []],
   [[], [], [], [], [], [], [0x1100010000000, 0x330003300], [0x1100001000000, 0x330003300], [],
    [], [], [0x1000011000000, 0x330003300], [0x100011000000, 0x330003300], [], [], [], [], [],
    [0x3300033000000, 0x330003000], [0x3300033000000, 0x330000300], [], [], [],
    [0x3300033000000, 0x300003300], [0x3300033000000, 0x30003300]],
   [[], [], [], [], [], [], [0x1100010000000, 0x330003300], [0x1100001000000, 0x330003300], [],
    [], [], [0x1000011000000, 0x330003300], [0x100011000000, 0x330003300], [], [], [], [], [],
    [0x3300033000000, 0x330003000], [0x3300033000000, 0x330000300], [], [], [],
    [0x3300033000000, 0x300003300], [0x3300033000000, 0x30003300]],
   [[], [], [], [], [], [], [], [], [0x110001000000000, 0x333303333], [0x110000100000000,
    0x333303333], [], [], [], [0x100001100000000, 0x333303333], [0x10001100000000, 0x333303333],
    [], [0x330003300000000, 0x331103310], [0x330003300000000, 0x331103301], [0x330003300000000,
    0x333303033], [0x330003300000000, 0x333300333], [], [0x330003300000000, 0x331003311],
    [0x330003300000000, 0x330103311], [0x330003300000000, 0x303303333], [0x330003300000000,
    0x33303333]],
   [[], [], [], [], [], [], [], [], [0x110001000000000, 0x333303333], [0x110000100000000,
    0x333303333], [], [], [], [0x100001100000000, 0x333303333], [0x10001100000000, 0x333303333],
    [], [0x330003300000000, 0x331103310], [0x330003300000000, 0x331103301], [0x330003300000000,
    0x333303033], [0x330003300000000, 0x333300333], [], [0x330003300000000, 0x331003311],
    [0x330003300000000, 0x330103311], [0x330003300000000, 0x303303333], [0x330003300000000,
    0x33303333]]]

/-- The algebra $188_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra188 : Representable (ComplexAlgebra ra188) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x73131831c5041041, 0x1efe310ffb184630])
    ra188Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
