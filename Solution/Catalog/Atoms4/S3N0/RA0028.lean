/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0028
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $28_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra28`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra28 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra28)⟩⟧ 0x32c823c4cc328421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $28_{65}$, a representation on 12 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra28Table : List (List (List ℕ)) :=
  [[[0x554], [0xaa8], [0x551], [0xaa2], [0x545], [0xa8a], [0x515], [0xa2a], [0x455], [0x8aa],
    [0x155], [0x2aa]],
   [[0x8a], [0x441], [0x228], [0x105], [0x8a0], [0x414], [0x282], [0x51], [0xa08], [0x144],
    [0x822], [0x510]],
   [[0xa20], [0x114], [0x882], [0x450], [0x20a], [0x141], [0x828], [0x504], [0xa2], [0x411],
    [0x288], [0x45]]]

/-- The algebra $28_{65}$ is representable: the table `ra28Table` is a representation on 12 points,
which comes from a colouring of the group `D12`. -/
theorem representable_ra28 : Representable (ComplexAlgebra ra28) :=
  IntegralAtom.representable_of_fastTable 0x32c823c4cc328421 12
    ra28Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
