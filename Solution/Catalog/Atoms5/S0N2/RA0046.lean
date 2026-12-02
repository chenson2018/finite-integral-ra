/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0046
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $46_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra46`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra46 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra46)⟩⟧ 0x10fd2d0fa1ca451d4f92cafa85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $46_{83}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra46Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [0x200000000000, 0x20001000], [], [], [], [0x10000000,
    0x10001000], [], [], [], [], [], [], [], [0x200010000000, 0x40000000], [], [], [],
    [0x100010000000, 0x3000], []],
   [[], [], [], [], [], [], [0x20201110000000, 0x20201011], [0x20201202000000, 0x20201012],
    [0x20203011000000, 0x20203011], [0x40200412000000, 0x40201012], [], [0x10001111000000,
    0x10101011], [], [0x103111000000, 0x10103011], [], [], [0x20201111000000, 0x40401010],
    [0x20201212000000, 0x40401002], [], [0x40201412000000, 0x40400012], [], [0x10101111000000,
    0x10003033], [], [0x10103111000000, 0x103033], []],
   [[], [], [], [], [], [], [], [0x222201000000000, 0x22201010], [], [0x242200010000000,
    0x42201010], [], [0x111001010000000, 0x11101010], [0x120201010000000, 0x21201010],
    [0x301103010000000, 0x11103010], [0x41201010000000, 0x41201010], [], [], [0x222201010000000,
    0x44401000], [], [0x242201010000000, 0x44400010], [], [0x111101010000000, 0x11003030],
    [0x121201010000000, 0x20203030], [0x311103010000000, 0x1103030], []],
   [[], [], [], [], [], [], [0x20200110000000, 0x20001111], [0x20200202000000, 0x20001212],
    [0x20200011000000, 0x20003111], [], [], [0x10000111000000, 0x10001111], [], [0x100111000000,
    0x10003111], [], [], [0x20200111000000, 0x40001110], [0x20200212000000, 0x40001202],
    [0x20200111000000, 0x40003011], [0x40200412000000, 0x40000412], [], [], [],
    [0x10100111000000, 0x3333], []],
   [[], [], [], [], [], [], [], [0x202201000000000, 0x222201000], [], [0x202200010000000,
    0x242201000], [], [0x101001010000000, 0x111101000], [0x100201010000000, 0x121201000], [],
    [0x1201010000000, 0x141201000], [], [], [], [], [0x202201010000000, 0x444400000], [],
    [0x101101010000000, 0x111003000], [0x101201010000000, 0x120203000], [0x301103010000000,
    0x301103000], [0x101201010000000, 0x41203000]]]

/-- The algebra $46_{83}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra46 : Representable (ComplexAlgebra ra46) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1, 4, 3]
    (FastRef.words [0x4f92cafa85041041, 0x10fd2d0fa1ca451d])
    ra46Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N2
