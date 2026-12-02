/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0061
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $61_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra61`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra61 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra61)⟩⟧ 0xc3db503cb8e45b8ac934ecd05041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $61_{83}$, a representation on 13 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra61Table : List (List (List ℕ)) :=
  [[[0x20a], [0x414], [0x828], [0x1050], [0xa1], [0x142], [0x284], [0x508], [0xa10], [0x1420],
    [0x841], [0x1082], [0x105]],
   [[0x1410], [0x821], [0x1042], [0x85], [0x10a], [0x214], [0x428], [0x850], [0x10a0], [0x141],
    [0x282], [0x504], [0xa08]],
   [[0x980], [0x1300], [0x601], [0xc02], [0x1804], [0x1009], [0x13], [0x26], [0x4c], [0x98],
    [0x130], [0x260], [0x4c0]],
   [[0x64], [0xc8], [0x190], [0x320], [0x640], [0xc80], [0x1900], [0x1201], [0x403], [0x806],
    [0x100c], [0x19], [0x32]]]

/-- The algebra $61_{83}$ is representable: the table `ra61Table` is a representation on 13 points,
which comes from a colouring of the group `Z13`. -/
theorem representable_ra61 : Representable (ComplexAlgebra ra61) :=
  IntegralAtom.representable_of_fastTable 0xc3db503cb8e45b8ac934ecd05041041 13
    ra61Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S0N2
