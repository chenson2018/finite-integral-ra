/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0020
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $20_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra20`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra20 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra20)⟩⟧ 0x23c832c4cc328421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $20_{37}$, a representation on 12 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra20Table : List (List (List ℕ)) :=
  [[[0x554], [0xaa8], [0x551], [0xaa2], [0x545], [0xa8a], [0x515], [0xa2a], [0x455], [0x8aa],
    [0x155], [0x2aa]],
   [[0x8a], [0x114], [0x228], [0x450], [0x8a0], [0x141], [0x282], [0x504], [0xa08], [0x411],
    [0x822], [0x45]],
   [[0xa20], [0x441], [0x882], [0x105], [0x20a], [0x414], [0x828], [0x51], [0xa2], [0x144],
    [0x288], [0x510]]]

/-- The algebra $20_{37}$ is representable: the table `ra20Table` is a representation on 12 points,
which comes from a colouring of the group `Z12`. -/
theorem representable_ra20 : Representable (ComplexAlgebra ra20) :=
  IntegralAtom.representable_of_fastTable 0x23c832c4cc328421 12
    ra20Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S1N1
