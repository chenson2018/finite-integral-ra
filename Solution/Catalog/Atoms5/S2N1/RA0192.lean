/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0192
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $192_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra192`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra192 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra192)⟩⟧ 0x1eda350dfa1a422011135a17c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $192_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra192Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x30004000], [], [], [], [], [], [], [0x3000001000000, 0x10000000], [], [], [],
    [0x4000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x101110000000, 0x110101101], [0x104301000000, 0x430104301],
    [0x101041000000, 0x110101101], [0x100131000000, 0x110101101], [], [0x1111000000,
    0x330304404], [], [], [], [], [0x301111000000, 0x110101100], [], [0x301141000000,
    0x110101001], [0x301131000000, 0x110100101], [], [0x401111000000, 0x110001101], [],
    [0x401141000000, 0x100101101], [0x401131000000, 0x10101101]],
   [[], [], [], [], [], [], [0x0, 0x100000100], [], [], [], [], [], [], [], [], [], [], [],
    [0x1000000, 0x100000000], [], [], [], [], [], [0x1000000, 0x100]],
   [[], [], [], [], [], [], [0x100001100000000, 0x111101101], [], [0x100001001000000,
    0x114101101], [0x100000101000000, 0x113101101], [], [], [], [], [0x1101000000, 0x333304404],
    [], [0x300001101000000, 0x111101100], [], [0x300001101000000, 0x114101001],
    [0x300001101000000, 0x113100101], [], [0x400001101000000, 0x111001101], [0x400004301000000,
    0x430104301], [0x400001101000000, 0x104101101], [0x400001101000000, 0x13101101]],
   [[], [], [], [], [], [], [0x10001100000000, 0x110101111], [], [0x10001001000000,
    0x110101141], [0x10000101000000, 0x110101131], [], [], [], [0x1101000000, 0x330304444], [],
    [], [0x30001101000000, 0x110101110], [0x30004301000000, 0x430104301], [0x30001101000000,
    0x110101041], [0x30001101000000, 0x110100131], [], [0x40001101000000, 0x110001111], [],
    [0x40001101000000, 0x100101141], [0x40001101000000, 0x10101131]]]

/-- The algebra $192_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra192 : Representable (ComplexAlgebra ra192) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x11135a17c5041041, 0x1eda350dfa1a4220])
    ra192Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
