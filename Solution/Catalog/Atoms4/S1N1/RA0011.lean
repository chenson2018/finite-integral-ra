/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0011
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $11_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra11`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra11 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra11)⟩⟧ 0xcd28dc2422d28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $11_{37}$, a representation on 14 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra11Table : List (List (List ℕ)) :=
  [[[0x2aaa], [0x1555], [0x2aaa], [0x1555], [0x2aaa], [0x1555], [0x2aaa], [0x1555], [0x2aaa],
    [0x1555], [0x2aaa], [0x1555], [0x2aaa], [0x1555]],
   [[0x114], [0x228], [0x450], [0x8a0], [0x1140], [0x2280], [0x501], [0xa02], [0x1404],
    [0x2808], [0x1011], [0x2022], [0x45], [0x8a]],
   [[0x1440], [0x2880], [0x1101], [0x2202], [0x405], [0x80a], [0x1014], [0x2028], [0x51],
    [0xa2], [0x144], [0x288], [0x510], [0xa20]]]

/-- The algebra $11_{37}$ is representable: the table `ra11Table` is a representation on 14 points,
which comes from a colouring of the group `Z14`. -/
theorem representable_ra11 : Representable (ComplexAlgebra ra11) :=
  IntegralAtom.representable_of_fastTable 0xcd28dc2422d28421 14
    ra11Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S1N1
