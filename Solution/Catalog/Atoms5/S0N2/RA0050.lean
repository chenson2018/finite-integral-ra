/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0050
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $50_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra50`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra50 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra50)⟩⟧ 0x10fdad0fa1ce459dcf92cefe85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $50_{83}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra50Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [0x200000000000, 0x20002000], [], [], [], [0x10000000,
    0x10001000], [], [], [], [], [], [], [], [0x100010000000, 0x40000000], [], [], [],
    [0x100010000000, 0x3000], []],
   [[], [], [], [], [], [], [0x220201110000000, 0x44403033], [0x220202202000000, 0x22202022],
    [0x340203012000000, 0x41203012], [0x340200412000000, 0x41203012], [], [0x110001111000000,
    0x11101011], [], [0x300103111000000, 0x11103011], [0x40101411000000, 0x41101011], [],
    [0x110101111000000, 0x44401010], [0x220202222000000, 0x44402002], [], [0x140101411000000,
    0x44400011], [], [0x110101111000000, 0x11003033], [0x220202222000000, 0x20203033],
    [0x310103111000000, 0x1103033], []],
   [[], [], [], [], [], [], [], [0x222201100000000, 0x44403033], [0x322203020000000,
    0x22203022], [0x242200420000000, 0x42202022], [], [0x111001110000000, 0x11101011],
    [0x220201110000000, 0x44403033], [0x301103110000000, 0x11103011], [0x41101410000000,
    0x41101011], [], [0x111101110000000, 0x44401010], [0x222201110000000, 0x44403003], [],
    [0x141101410000000, 0x44400011], [], [0x111101110000000, 0x11003033], [0x222201110000000,
    0x40403033], [0x311103110000000, 0x1103033], []],
   [[], [], [], [], [], [], [0x23300230000000, 0x20003233], [0x22200202000000, 0x20002222],
    [0x22200011000000, 0x40003333], [], [], [0x11000111000000, 0x10001111], [0x10300133000000,
    0x10003133], [0x1100111000000, 0x10003111], [], [], [0x11100111000000, 0x40001110],
    [0x41200412000000, 0x40003402], [0x11100111000000, 0x40003011], [0x41100411000000,
    0x40000411], [], [], [], [0x11100111000000, 0x3333], []],
   [[], [], [], [], [], [], [0x303303030000000, 0x111103000], [0x202202002000000, 0x222202000],
    [], [0x202200011000000, 0x444403000], [], [0x101001011000000, 0x111101000],
    [0x300303033000000, 0x222203000], [], [0x1101011000000, 0x141101000], [], [], [], [],
    [0x101101011000000, 0x444400000], [], [0x101101011000000, 0x111003000], [0x301203012000000,
    0x340203000], [0x301103011000000, 0x301103000], [0x101101011000000, 0x41103000]]]

/-- The algebra $50_{83}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra50 : Representable (ComplexAlgebra ra50) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1, 4, 3]
    (FastRef.words [0xcf92cefe85041041, 0x10fdad0fa1ce459d])
    ra50Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N2
