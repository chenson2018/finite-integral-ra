/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0197
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $197_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra197`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra197 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra197)⟩⟧ 0x1efe350ffb1a463051135a1745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $197_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra197Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x30003000], [], [], [], [], [], [0x1000000,
    0x30003000], [], [], [], [], [], [], [0x3000001000000, 0x30000000], [], [], [],
    [0x3000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [0x103300000000, 0x330103301], [0x103030000000, 0x330103301],
    [0x100330000000, 0x330103301], [], [0x1110000000, 0x330303303], [], [], [], [],
    [0x301110000000, 0x330303300], [], [0x301130000000, 0x330303003], [0x301130000000,
    0x330300303], [], [0x301110000000, 0x330003303], [], [0x301130000000, 0x300303303],
    [0x301130000000, 0x30303303]],
   [[], [], [], [], [], [], [0x1000000000000, 0x330003300], [], [], [], [], [], [0x1000000,
    0x330003300], [], [], [], [], [], [0x3000001000000, 0x330003000], [0x3000001000000,
    0x330000300], [], [], [], [0x3000001000000, 0x300003300], [0x3000001000000, 0x30003300]],
   [[], [], [], [], [], [], [0x110003300000000, 0x331303313], [], [0x110003003000000,
    0x333103331], [0x110000303000000, 0x333103331], [], [], [], [0x200001101000000,
    0x333303333], [0x20001101000000, 0x333303333], [], [0x330001103000000, 0x331303310],
    [0x330003301000000, 0x332103301], [0x330001101000000, 0x333303033], [0x330001101000000,
    0x333300333], [], [0x330001103000000, 0x331003313], [0x330003301000000, 0x330103321],
    [0x330001101000000, 0x303303333], [0x330001101000000, 0x33303333]],
   [[], [], [], [], [], [], [0x110003300000000, 0x331303313], [], [0x110003003000000,
    0x333103331], [0x110000303000000, 0x333103331], [], [], [], [0x200001101000000,
    0x333303333], [0x20001101000000, 0x333303333], [], [0x330001103000000, 0x331303310],
    [0x330003301000000, 0x332103301], [0x330001101000000, 0x333303033], [0x330001101000000,
    0x333300333], [], [0x330001103000000, 0x331003313], [0x330003301000000, 0x330103321],
    [0x330001101000000, 0x303303333], [0x330001101000000, 0x33303333]]]

/-- The algebra $197_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra197 : Representable (ComplexAlgebra ra197) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x51135a1745041041, 0x1efe350ffb1a4630])
    ra197Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
