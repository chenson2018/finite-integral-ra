/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0233
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $233_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra233`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra233 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra233)⟩⟧ 0x10e92d0da1c24589fb104e77c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $233_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra233Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x10002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x1000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x101101110000000, 0x101011], [0x201102101000000, 0x102011],
    [0x301103011000000, 0x103011], [0x202100421000000, 0x102021], [], [0x101001111000000,
    0x102022], [0x200102111000000, 0x102022], [], [0x2102421000000, 0x102022], [],
    [0x202201111000000, 0x402020], [0x202202111000000, 0x402002], [], [0x202202421000000,
    0x400022], [], [0x101101111000000, 0x3033], [], [], []],
   [[], [], [], [], [], [], [0x111100110000000, 0x11100010], [0x211100101000000, 0x11100010],
    [0x311100011000000, 0x11100010], [], [], [0x111000111000000, 0x11100020],
    [0x210100111000000, 0x11100020], [0x301100111000000, 0x11100020], [0x42100421000000,
    0x42100020], [], [], [0x222200111000000, 0x44400000], [], [], [], [0x111100111000000,
    0x11000030], [0x211100111000000, 0x10100030], [0x311100111000000, 0x1100030], []],
   [[], [], [], [], [], [], [0x1000110000000, 0x10001110], [0x1000101000000, 0x10002110],
    [0x1000011000000, 0x10003110], [], [], [], [0x111000000, 0x10002220], [], [], [], [],
    [0x2000111000000, 0x40002200], [0x2000111000000, 0x40003020], [0x2000421000000, 0x40000420],
    [], [], [], [0x1000111000000, 0x3330], []],
   [[], [], [], [], [], [], [0x101100000000000, 0x110101000], [], [], [], [],
    [0x101000001000000, 0x110102000], [0x200100001000000, 0x210102000], [], [0x2100001000000,
    0x240102000], [], [], [], [], [0x202200001000000, 0x440400000], [], [0x101100001000000,
    0x110003000], [], [0x301100001000000, 0x300103000], [0x202100001000000, 0x40103000]]]

/-- The algebra $233_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra233 : Representable (ComplexAlgebra ra233) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xfb104e77c5041041, 0x10e92d0da1c24589])
    ra233Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
