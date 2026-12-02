/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0048
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $48_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra48`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra48 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra48)⟩⟧ 0x10fd2d0fa1ca451d6f92cafb85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $48_{83}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra48Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [0x100000000000, 0x20001000], [], [], [], [0x10000000,
    0x10001000], [], [], [], [], [], [], [], [0x200010000000, 0x40000000], [], [], [],
    [0x100010000000, 0x3000], []],
   [[], [], [], [], [], [], [0x11101110000000, 0x20201011], [0x21101201000000, 0x20201011],
    [0x11103011000000, 0x20203011], [0x41200412000000, 0x40201012], [], [0x11001111000000,
    0x10101011], [0x20101211000000, 0x20101011], [0x1103111000000, 0x10103011], [], [],
    [0x22201111000000, 0x40401010], [0x22201211000000, 0x40401001], [], [0x42201412000000,
    0x40400012], [], [0x11101111000000, 0x10003033], [], [0x11103111000000, 0x103033], []],
   [[], [], [], [], [], [], [0x111101010000000, 0x22201010], [0x121101001000000, 0x22201010],
    [], [0x141200012000000, 0x42201010], [], [0x111001011000000, 0x11101010],
    [0x120101011000000, 0x21101010], [0x301103011000000, 0x11103010], [0x41201012000000,
    0x41201010], [], [], [0x222201011000000, 0x44401000], [], [0x242201012000000, 0x44400010],
    [], [0x111101011000000, 0x11003030], [0x121101011000000, 0x20103030], [0x311103011000000,
    0x1103030], []],
   [[], [], [], [], [], [], [0x10100110000000, 0x20001111], [0x20100201000000, 0x20001211],
    [0x10100011000000, 0x20003111], [], [], [0x10000111000000, 0x10001111], [], [0x100111000000,
    0x10003111], [], [], [0x20200111000000, 0x40001110], [0x20200211000000, 0x40001201],
    [0x20200111000000, 0x40003011], [0x40200412000000, 0x40000412], [], [], [],
    [0x10100111000000, 0x3333], []],
   [[], [], [], [], [], [], [], [0x101101000000000, 0x222201000], [], [0x101200010000000,
    0x242201000], [], [0x101001010000000, 0x111101000], [0x100101010000000, 0x121101000], [],
    [0x1201010000000, 0x141201000], [], [], [], [], [0x202201010000000, 0x444400000], [],
    [0x101101010000000, 0x111003000], [0x101101010000000, 0x120103000], [0x301103010000000,
    0x301103000], [0x101201010000000, 0x41203000]]]

/-- The algebra $48_{83}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra48 : Representable (ComplexAlgebra ra48) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1, 4, 3]
    (FastRef.words [0x6f92cafb85041041, 0x10fd2d0fa1ca451d])
    ra48Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N2
