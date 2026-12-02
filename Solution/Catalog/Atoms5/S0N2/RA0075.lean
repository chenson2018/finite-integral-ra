/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0075
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $75_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra75`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra75 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra75)⟩⟧ 0x1cfdbd0febce45bdef93ceff85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $75_{83}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra75Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [0x100000000000, 0x10001000], [], [], [], [0x10000000,
    0x10001000], [], [], [], [], [], [], [], [0x100010000000, 0x20000000], [], [], [],
    [0x100010000000, 0x1000], []],
   [[], [], [], [], [], [], [0x111101110000000, 0x11101111], [0x111101101000000, 0x11101111],
    [0x111101011000000, 0x11101111], [0x121100211000000, 0x21101211], [], [0x111001111000000,
    0x11101111], [0x110101111000000, 0x11101111], [0x101101111000000, 0x11101111],
    [0x21101211000000, 0x21101211], [], [0x111101111000000, 0x22201110], [0x111101111000000,
    0x22201101], [0x111101111000000, 0x22201011], [0x121101211000000, 0x22200211], [],
    [0x111101111000000, 0x11001111], [0x111101111000000, 0x10101111], [0x111101111000000,
    0x1101111], []],
   [[], [], [], [], [], [], [0x111101110000000, 0x111101011], [0x111101101000000, 0x111101011],
    [0x111101011000000, 0x111101011], [0x121100211000000, 0x121101011], [], [0x111001111000000,
    0x111101011], [0x110101111000000, 0x111101011], [0x101101111000000, 0x111101011],
    [0x21101211000000, 0x121101011], [], [0x111101111000000, 0x222201010], [0x111101111000000,
    0x222201001], [], [0x121101211000000, 0x222200011], [], [0x111101111000000, 0x111001011],
    [0x111101111000000, 0x110101011], [0x111101111000000, 0x101101011], [0x121101211000000,
    0x21101011]],
   [[], [], [], [], [], [], [0x11101110000000, 0x110101111], [0x11101101000000, 0x110101111],
    [0x11101011000000, 0x110101111], [0x21100211000000, 0x120101211], [], [0x11001111000000,
    0x110101111], [0x10101111000000, 0x110101111], [0x1101111000000, 0x110101111], [], [],
    [0x11101111000000, 0x220201110], [0x11101111000000, 0x220201101], [0x11101111000000,
    0x330301011], [0x21101211000000, 0x220200211], [], [0x11101111000000, 0x110001111], [],
    [0x11101111000000, 0x100101111], [0x31101311000000, 0x30101311]],
   [[], [], [], [], [], [], [0x111101010000000, 0x111101110], [0x111101001000000, 0x111101110],
    [], [0x121100011000000, 0x121101210], [], [0x111001011000000, 0x111101110],
    [0x110101011000000, 0x111101110], [0x101101011000000, 0x111101110], [0x21101011000000,
    0x121101210], [], [], [0x111101011000000, 0x222201100], [0x111101011000000, 0x333301010],
    [0x121101011000000, 0x222200210], [], [0x111101011000000, 0x111001110], [0x111101011000000,
    0x110101110], [0x111101011000000, 0x101101110], [0x131101011000000, 0x31101310]]]

/-- The algebra $75_{83}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra75 : Representable (ComplexAlgebra ra75) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1, 4, 3]
    (FastRef.words [0xef93ceff85041041, 0x1cfdbd0febce45bd])
    ra75Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N2
