/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0006
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $6_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra6`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra6 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra6)⟩⟧ 0xcf88fc4484328421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $6_{37}$, a representation on 21 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra6Table : List (List (List ℕ)) :=
  [[[0x4080], [0x8100], [0x10200], [0x20400], [0x40800], [0x81000], [0x102000], [0x4001],
    [0x8002], [0x10004], [0x20008], [0x40010], [0x80020], [0x100040], [0x81], [0x102], [0x204],
    [0x408], [0x810], [0x1020], [0x2040]],
   [[0x58b16], [0xb162c], [0x162c58], [0xc58b1], [0x18b162], [0x1162c5], [0x2c58b], [0x58b16],
    [0xb162c], [0x162c58], [0xc58b1], [0x18b162], [0x1162c5], [0x2c58b], [0x58b16], [0xb162c],
    [0x162c58], [0xc58b1], [0x18b162], [0x1162c5], [0x2c58b]],
   [[0x1a3468], [0x1468d1], [0x8d1a3], [0x11a346], [0x3468d], [0x68d1a], [0xd1a34], [0x1a3468],
    [0x1468d1], [0x8d1a3], [0x11a346], [0x3468d], [0x68d1a], [0xd1a34], [0x1a3468], [0x1468d1],
    [0x8d1a3], [0x11a346], [0x3468d], [0x68d1a], [0xd1a34]]]

/-- The algebra $6_{37}$ is representable: the table `ra6Table` is a representation on 21 points,
which comes from a colouring of the group `Z21`. -/
theorem representable_ra6 : Representable (ComplexAlgebra ra6) :=
  IntegralAtom.representable_of_fastTable 0xcf88fc4484328421 21
    ra6Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S1N1
