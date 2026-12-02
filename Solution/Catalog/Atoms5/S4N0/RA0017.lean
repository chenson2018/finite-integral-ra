/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0017
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $17_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra17`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra17 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra17)⟩⟧ 0xf8421081d0844103312083145041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $17_{3013}$, a representation on 20 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra17Table : List (List (List ℕ)) :=
  [[[0x10010], [0x20020], [0x40040], [0x80080], [0x101], [0x202], [0x404], [0x808], [0x1010],
    [0x2020], [0x4040], [0x8080], [0x10100], [0x20200], [0x40400], [0x80800], [0x1001],
    [0x2002], [0x4004], [0x8008]],
   [[0x1100], [0x2200], [0x4400], [0x8800], [0x11000], [0x22000], [0x44000], [0x88000],
    [0x10001], [0x20002], [0x40004], [0x80008], [0x11], [0x22], [0x44], [0x88], [0x110],
    [0x220], [0x440], [0x880]],
   [[0x44444], [0x88888], [0x11111], [0x22222], [0x44444], [0x88888], [0x11111], [0x22222],
    [0x44444], [0x88888], [0x11111], [0x22222], [0x44444], [0x88888], [0x11111], [0x22222],
    [0x44444], [0x88888], [0x11111], [0x22222]],
   [[0xaaaaa], [0x55555], [0xaaaaa], [0x55555], [0xaaaaa], [0x55555], [0xaaaaa], [0x55555],
    [0xaaaaa], [0x55555], [0xaaaaa], [0x55555], [0xaaaaa], [0x55555], [0xaaaaa], [0x55555],
    [0xaaaaa], [0x55555], [0xaaaaa], [0x55555]]]

/-- The algebra $17_{3013}$ is representable: the table `ra17Table` is a representation on 20
points, which comes from a colouring of the group `Z20`. -/
theorem representable_ra17 : Representable (ComplexAlgebra ra17) :=
  IntegralAtom.representable_of_fastTable 0xf8421081d0844103312083145041041 20
    ra17Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
