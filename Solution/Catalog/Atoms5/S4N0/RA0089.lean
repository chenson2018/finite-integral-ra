/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0089
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $89_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra89`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra89 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra89)⟩⟧ 0xf8421080c4c440436120c60c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $89_{3013}$, a representation on 24 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra89Table : List (List (List ℕ)) :=
  [[[0x111110], [0x222220], [0x444440], [0x888880], [0x111101], [0x222202], [0x444404],
    [0x888808], [0x111011], [0x222022], [0x444044], [0x888088], [0x110111], [0x220222],
    [0x440444], [0x880888], [0x101111], [0x202222], [0x404444], [0x808888], [0x11111],
    [0x22222], [0x44444], [0x88888]],
   [[0x2022], [0x101001], [0x8088], [0x404004], [0x20220], [0x10011], [0x80880], [0x40044],
    [0x202200], [0x100110], [0x808800], [0x400440], [0x22002], [0x1101], [0x88008], [0x4404],
    [0x220020], [0x11010], [0x880080], [0x44040], [0x200202], [0x110100], [0x800808],
    [0x440400]],
   [[0x220200], [0x10110], [0x880800], [0x40440], [0x202002], [0x101100], [0x808008],
    [0x404400], [0x20022], [0x11001], [0x80088], [0x44004], [0x200220], [0x110010], [0x800880],
    [0x440040], [0x2202], [0x100101], [0x8808], [0x400404], [0x22020], [0x1011], [0x88080],
    [0x4044]],
   [[0xcccccc], [0xcccccc], [0x333333], [0x333333], [0xcccccc], [0xcccccc], [0x333333],
    [0x333333], [0xcccccc], [0xcccccc], [0x333333], [0x333333], [0xcccccc], [0xcccccc],
    [0x333333], [0x333333], [0xcccccc], [0xcccccc], [0x333333], [0x333333], [0xcccccc],
    [0xcccccc], [0x333333], [0x333333]]]

/-- The algebra $89_{3013}$ is representable: the table `ra89Table` is a representation on 24
points, which comes from a colouring of the group `D24`. -/
theorem representable_ra89 : Representable (ComplexAlgebra ra89) :=
  IntegralAtom.representable_of_fastTable 0xf8421080c4c440436120c60c5041041 24
    ra89Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
