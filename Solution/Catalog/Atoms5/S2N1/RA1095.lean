/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1095
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1095_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1095`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1095 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1095)⟩⟧ 0x16cb9d0cbad643ad9c11d6c645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1095_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1095Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x3000000000000, 0x10004000], [], [], [], [], [], [0x3000000,
    0x10004000], [], [], [], [], [], [], [0x1000001000000, 0x40000000], [], [], [],
    [0x1000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x330003000000000, 0x101100444], [0x340000400000000,
    0x301100411], [], [], [], [0x300003300000000, 0x101100444], [0x40003400000000, 0x301100411],
    [], [0x110001100000000, 0x404400330], [0x110001100000000, 0x404400303], [0x130001300000000,
    0x104400044], [], [], [0x110001100000000, 0x404000333], [0x110001100000000, 0x400400333],
    [], [0x410004100000000, 0x3300133]],
   [[], [], [], [], [], [], [], [], [0x330003000000000, 0x101100444], [0x340000400000000,
    0x301100411], [], [], [], [0x300003300000000, 0x101100444], [0x40003400000000, 0x301100411],
    [], [0x110001100000000, 0x404400330], [0x110001100000000, 0x404400303], [0x130001300000000,
    0x104400044], [], [], [0x110001100000000, 0x404000333], [0x110001100000000, 0x400400333],
    [], [0x410004100000000, 0x3300133]],
   [[], [], [], [], [], [], [0x403304030000000, 0x13304100], [0x403304003000000, 0x13304100],
    [], [0x303300033000000, 0x11104400], [], [0x403004033000000, 0x13304100],
    [0x400304033000000, 0x13304100], [], [0x3303033000000, 0x11104400], [], [], [],
    [0x101101011000000, 0x44403000], [0x301103011000000, 0x41100400], [], [0x104401044000000,
    0x34001300], [0x104401044000000, 0x30401300], [0x101101011000000, 0x4403300], []],
   [[], [], [], [], [], [], [0x33300330000000, 0x110004044], [0x33300303000000, 0x110004044],
    [0x34400044000000, 0x130001044], [], [], [0x33000333000000, 0x110004044], [0x30300333000000,
    0x110004044], [0x4400344000000, 0x130001044], [], [], [0x13300133000000, 0x410004030],
    [0x13300133000000, 0x410004003], [], [0x11100111000000, 0x440000033], [], [], [],
    [0x41100411000000, 0x300003011], [0x11100111000000, 0x40003033]]]

/-- The algebra $1095_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1095 : Representable (ComplexAlgebra ra1095) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x9c11d6c645041041, 0x16cb9d0cbad643ad])
    ra1095Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
