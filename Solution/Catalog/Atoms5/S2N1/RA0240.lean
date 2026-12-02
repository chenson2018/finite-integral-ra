/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0240
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $240_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra240`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra240 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra240)⟩⟧ 0x10fd2d0fa1ca4599fb124e77c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $240_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra240Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x10002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x1000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x101101110000000, 0x10101011], [0x201102101000000, 0x10102011],
    [0x301103011000000, 0x10103011], [0x202100421000000, 0x40102021], [], [0x101001111000000,
    0x10102022], [0x200102111000000, 0x10102022], [], [0x2102421000000, 0x40102022], [],
    [0x202201111000000, 0x40402020], [0x202202111000000, 0x40402002], [], [0x202202421000000,
    0x40400022], [], [0x101101111000000, 0x10003033], [], [0x301103111000000, 0x103033], []],
   [[], [], [], [], [], [], [0x111100110000000, 0x11101010], [0x211100101000000, 0x11102010],
    [0x311100011000000, 0x11103010], [], [], [0x111000111000000, 0x11102020],
    [0x210100111000000, 0x11102020], [0x301100111000000, 0x11103020], [0x42100421000000,
    0x42102020], [], [], [0x222200111000000, 0x44402000], [], [0x242200421000000, 0x44400020],
    [], [0x111100111000000, 0x11003030], [0x211100111000000, 0x10103030], [0x311100111000000,
    0x1103030], []],
   [[], [], [], [], [], [], [0x11000110000000, 0x10001111], [0x11000101000000, 0x10002111],
    [0x11000011000000, 0x10003111], [], [], [], [0x10000111000000, 0x10002222],
    [0x1000111000000, 0x10003333], [], [], [0x42000421000000, 0x40002420], [0x22000111000000,
    0x40002202], [0x22000111000000, 0x40003033], [0x42000421000000, 0x40000421], [], [], [],
    [0x11000111000000, 0x3333], []],
   [[], [], [], [], [], [], [0x101101000000000, 0x111101000], [], [], [0x202200001000000,
    0x444402000], [], [0x101001001000000, 0x111102000], [0x200102001000000, 0x211102000], [],
    [0x2201001000000, 0x444402000], [], [], [], [], [0x202201001000000, 0x444400000], [],
    [0x101101001000000, 0x111003000], [0x301103001000000, 0x310103000], [0x301103001000000,
    0x301103000], [0x202201001000000, 0x44403000]]]

/-- The algebra $240_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra240 : Representable (ComplexAlgebra ra240) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xfb124e77c5041041, 0x10fd2d0fa1ca4599])
    ra240Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
