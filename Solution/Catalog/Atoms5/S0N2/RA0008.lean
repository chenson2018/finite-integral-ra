/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0008
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $8_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra8`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra8 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra8)⟩⟧ 0x8090500c08241086f9042f985041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $8_{83}$, a representation on 21 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra8Table : List (List (List ℕ)) :=
  [[[0x58b16], [0xb162c], [0x162c58], [0xc58b1], [0x18b162], [0x1162c5], [0x2c58b], [0x58b16],
    [0xb162c], [0x162c58], [0xc58b1], [0x18b162], [0x1162c5], [0x2c58b], [0x58b16], [0xb162c],
    [0x162c58], [0xc58b1], [0x18b162], [0x1162c5], [0x2c58b]],
   [[0x1a3468], [0x1468d1], [0x8d1a3], [0x11a346], [0x3468d], [0x68d1a], [0xd1a34], [0x1a3468],
    [0x1468d1], [0x8d1a3], [0x11a346], [0x3468d], [0x68d1a], [0xd1a34], [0x1a3468], [0x1468d1],
    [0x8d1a3], [0x11a346], [0x3468d], [0x68d1a], [0xd1a34]],
   [[0x80], [0x100], [0x200], [0x400], [0x800], [0x1000], [0x2000], [0x4000], [0x8000],
    [0x10000], [0x20000], [0x40000], [0x80000], [0x100000], [0x1], [0x2], [0x4], [0x8], [0x10],
    [0x20], [0x40]],
   [[0x4000], [0x8000], [0x10000], [0x20000], [0x40000], [0x80000], [0x100000], [0x1], [0x2],
    [0x4], [0x8], [0x10], [0x20], [0x40], [0x80], [0x100], [0x200], [0x400], [0x800], [0x1000],
    [0x2000]]]

/-- The algebra $8_{83}$ is representable: the table `ra8Table` is a representation on 21 points,
which comes from a colouring of the group `Z21`. -/
theorem representable_ra8 : Representable (ComplexAlgebra ra8) :=
  IntegralAtom.representable_of_fastTable 0x8090500c08241086f9042f985041041 21
    ra8Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S0N2
