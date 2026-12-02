/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0198
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $198_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra198`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra198 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra198)⟩⟧ 0x1efe350ffb1a463051135a17c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $198_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra198Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x30003000], [], [], [], [], [], [], [0x3000001000000, 0x10000000], [], [], [],
    [0x3000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x101110000000, 0x110101101], [0x103301000000, 0x330103301],
    [0x101031000000, 0x110101101], [0x100131000000, 0x110101101], [], [0x1111000000,
    0x330303303], [], [], [], [], [0x301111000000, 0x110101100], [], [0x301131000000,
    0x110101001], [0x301131000000, 0x110100101], [], [0x301111000000, 0x110001101], [],
    [0x301131000000, 0x100101101], [0x301131000000, 0x10101101]],
   [[], [], [], [], [], [], [0x1000000000000, 0x110001100], [], [], [], [], [], [0x1000000,
    0x330003300], [], [], [], [], [], [0x3000001000000, 0x110001000], [0x3000001000000,
    0x110000100], [], [], [], [0x3000001000000, 0x100001100], [0x3000001000000, 0x10001100]],
   [[], [], [], [], [], [], [0x110001100000000, 0x111101111], [], [0x110001001000000,
    0x113101131], [0x110000101000000, 0x113101131], [], [], [], [0x200001101000000,
    0x333303333], [0x20001101000000, 0x333303333], [], [0x330001101000000, 0x111101110],
    [0x330003301000000, 0x332103301], [0x330001101000000, 0x113101031], [0x330001101000000,
    0x113100131], [], [0x330001101000000, 0x111001111], [0x330003301000000, 0x330103321],
    [0x330001101000000, 0x103101131], [0x330001101000000, 0x13101131]],
   [[], [], [], [], [], [], [0x110001100000000, 0x111101111], [], [0x110001001000000,
    0x113101131], [0x110000101000000, 0x113101131], [], [], [], [0x200001101000000,
    0x333303333], [0x20001101000000, 0x333303333], [], [0x330001101000000, 0x111101110],
    [0x330003301000000, 0x332103301], [0x330001101000000, 0x113101031], [0x330001101000000,
    0x113100131], [], [0x330001101000000, 0x111001111], [0x330003301000000, 0x330103321],
    [0x330001101000000, 0x103101131], [0x330001101000000, 0x13101131]]]

/-- The algebra $198_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra198 : Representable (ComplexAlgebra ra198) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x51135a17c5041041, 0x1efe350ffb1a4630])
    ra198Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
