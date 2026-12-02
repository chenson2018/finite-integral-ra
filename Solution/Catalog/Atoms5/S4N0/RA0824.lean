/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0824
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $824_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra824`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra824 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra824)⟩⟧ 0x991990935d6419dff1196f3c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $824_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra824Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x200000100], [], [], [], [], [], [0x1000000,
    0x100000200], [], [], [], [], [], [0x2000001000000, 0x100000000], [], [], [], [], [],
    [0x2000002000000, 0x100]],
   [[], [], [], [], [], [], [0x212200110000000, 0x22002022], [0x222200101000000, 0x22002022],
    [0x122200011000000, 0x22001022], [], [], [0x222000111000000, 0x11002022],
    [0x220200111000000, 0x11002022], [0x102200211000000, 0x21001022], [0x12200112000000,
    0x11003022], [], [0x222200111000000, 0x11002020], [0x222200111000000, 0x11002002], [],
    [0x312200112000000, 0x11000022], [], [], [0x122100222000000, 0x30001011],
    [0x122100222000000, 0x3001011], []],
   [[], [], [], [], [], [], [0x212202110000000, 0x2200122], [0x222201101000000, 0x2200222],
    [0x122201011000000, 0x2200222], [0x312200112000000, 0x2200122], [], [0x222002111000000,
    0x1100222], [0x220201111000000, 0x1100222], [0x102201211000000, 0x1100222],
    [0x12203112000000, 0x1200122], [], [0x222202111000000, 0x1100220], [0x222201111000000,
    0x1100202], [0x122201211000000, 0x1100022], [], [], [0x222102222000000, 0x3000111],
    [0x122102222000000, 0x300111], [], []],
   [[], [], [], [], [], [], [0x12202010000000, 0x200200120], [0x22101001000000, 0x200200220],
    [], [0x12200012000000, 0x300200120], [], [0x22002011000000, 0x200100220], [0x20201011000000,
    0x100100220], [0x2201011000000, 0x100100220], [], [], [], [0x22201011000000, 0x100100200],
    [0x22201011000000, 0x100100020], [], [], [0x22102022000000, 0x300000110], [], [],
    [0x12203022000000, 0x300110]],
   [[], [], [], [], [], [], [], [0x2200100000000, 0x20002002], [0x2200010000000, 0x20001002],
    [], [], [0x2000110000000, 0x10002002], [0x200110000000, 0x10002002], [], [], [],
    [0x2200110000000, 0x10002000], [], [], [0x2200110000000, 0x10000002], [], [], [],
    [0x2100220000000, 0x1001], []]]

/-- The algebra $824_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra824 : Representable (ComplexAlgebra ra824) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xff1196f3c5041041, 0x991990935d6419d])
    ra824Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
