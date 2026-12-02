/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1056
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1056_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1056`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1056 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1056)⟩⟧ 0x1efebd0ffb5e46b45c13dec6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1056_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1056Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x3000000000000, 0x30003000], [], [], [], [], [], [0x3000000,
    0x30003000], [], [], [], [], [], [], [0x3000001000000, 0x30000000], [], [], [],
    [0x3000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x330001100000000, 0x333303333], [], [0x330001001000000,
    0x333303333], [0x330000101000000, 0x333303333], [], [], [], [0x200003303000000,
    0x333303333], [0x20003303000000, 0x333303333], [], [0x330001101000000, 0x333303330],
    [0x330003303000000, 0x332303303], [0x330001101000000, 0x333303033], [0x330001101000000,
    0x333300333], [], [0x330001101000000, 0x333003333], [0x330003303000000, 0x330303323],
    [0x330001101000000, 0x303303333], [0x330001101000000, 0x33303333]],
   [[], [], [], [], [], [], [], [], [0x3001000000000, 0x330303303], [0x3000100000000,
    0x330303303], [], [], [0x3300000000, 0x330303303], [], [], [], [0x3001100000000,
    0x330303300], [], [0x3001100000000, 0x330303003], [0x3001100000000, 0x330300303], [],
    [0x3001100000000, 0x330003303], [], [0x3001100000000, 0x300303303], [0x3001100000000,
    0x30303303]],
   [[], [], [], [], [], [], [0x330301130000000, 0x333303333], [0x330303303000000, 0x332303323],
    [0x330301011000000, 0x333303333], [0x330300111000000, 0x333303333], [], [0x220003333000000,
    0x333303333], [], [0x200203333000000, 0x333303333], [0x20203333000000, 0x333303333], [],
    [0x330101131000000, 0x333303330], [0x330303323000000, 0x332303303], [0x330101111000000,
    0x333303033], [0x330101111000000, 0x333300333], [], [0x330101131000000, 0x333003333],
    [0x330303323000000, 0x330303323], [0x330101111000000, 0x303303333], [0x330101111000000,
    0x33303333]],
   [[], [], [], [], [], [], [0x330301130000000, 0x333303333], [0x330303303000000, 0x332303323],
    [0x330301011000000, 0x333303333], [0x330300111000000, 0x333303333], [], [0x220003333000000,
    0x333303333], [], [0x200203333000000, 0x333303333], [0x20203333000000, 0x333303333], [],
    [0x330101131000000, 0x333303330], [0x330303323000000, 0x332303303], [0x330101111000000,
    0x333303033], [0x330101111000000, 0x333300333], [], [0x330101131000000, 0x333003333],
    [0x330303323000000, 0x330303323], [0x330101111000000, 0x303303333], [0x330101111000000,
    0x33303333]]]

/-- The algebra $1056_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1056 : Representable (ComplexAlgebra ra1056) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x5c13dec6c5041041, 0x1efebd0ffb5e46b4])
    ra1056Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
