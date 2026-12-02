/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0400
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $400_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra400`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra400 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra400)⟩⟧ 0x16ff3d0fbbda47b9bb135e77c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $400_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra400Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x10003000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x1000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x101101110000000, 0x110101111], [0x301103101000000, 0x310103111],
    [0x101101011000000, 0x110101111], [0x302100421000000, 0x340103421], [], [0x101001111000000,
    0x110103333], [0x400404444000000, 0x440404444], [], [0x4404424000000, 0x440404424], [],
    [0x202201111000000, 0x440403330], [0x204204444000000, 0x440404404], [0x303301111000000,
    0x110101011], [0x303301131000000, 0x110100131], [], [0x101101111000000, 0x110001111], [],
    [0x101101111000000, 0x100101111], [0x103101131000000, 0x10101131]],
   [[], [], [], [], [], [], [0x110100110000000, 0x111101110], [0x310100101000000, 0x311103110],
    [0x110100011000000, 0x111101110], [], [], [0x110000111000000, 0x111103330], [],
    [0x100100111000000, 0x111103330], [0x40100421000000, 0x342103420], [], [],
    [0x220200111000000, 0x444403300], [0x330300111000000, 0x111101010], [0x440400424000000,
    0x442400420], [], [0x110100111000000, 0x111001110], [0x310100111000000, 0x310103110],
    [0x110100111000000, 0x101101110], [0x110100131000000, 0x13101130]],
   [[], [], [], [], [], [], [0x111001110000000, 0x11101111], [0x311003101000000, 0x11103111],
    [0x111001011000000, 0x11101111], [0x113000131000000, 0x13101131], [], [],
    [0x440004444000000, 0x44404444], [0x101001111000000, 0x11103333], [0x44004424000000,
    0x42404424], [], [0x333001111000000, 0x11101110], [0x333003111000000, 0x11103101],
    [0x222001111000000, 0x44403033], [0x342003421000000, 0x42100421], [], [0x111001111000000,
    0x11001111], [0x311003111000000, 0x10103111], [0x111001111000000, 0x1101111], []],
   [[], [], [], [], [], [], [0x111101100000000, 0x111101011], [], [0x111101001000000,
    0x111101011], [0x113100101000000, 0x113101031], [], [0x111001101000000, 0x111103033],
    [0x440404404000000, 0x444404044], [0x101101101000000, 0x111103033], [0x13101101000000,
    0x113103033], [], [0x333301101000000, 0x111101010], [0x224204404000000, 0x444404004], [],
    [0x222201101000000, 0x444400033], [], [0x111101101000000, 0x111001011], [0x311103101000000,
    0x310103011], [0x111101101000000, 0x101101011], [0x113101101000000, 0x13101031]]]

/-- The algebra $400_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra400 : Representable (ComplexAlgebra ra400) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xbb135e77c5041041, 0x16ff3d0fbbda47b9])
    ra400Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
