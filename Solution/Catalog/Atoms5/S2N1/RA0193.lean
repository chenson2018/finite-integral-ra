/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0193
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $193_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra193`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra193 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra193)⟩⟧ 0x63e35039b1a463051135a1745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $193_{1316}$, a representation on 30 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra193Table : List (List (List ℕ)) :=
  [[[0x18c6318c], [0x318c6318], [0x2318c631], [0x6318c63], [0xc6318c6], [0x18c6318c],
    [0x318c6318], [0x2318c631], [0x6318c63], [0xc6318c6], [0x18c6318c], [0x318c6318],
    [0x2318c631], [0x6318c63], [0xc6318c6], [0x18c6318c], [0x318c6318], [0x2318c631],
    [0x6318c63], [0xc6318c6], [0x18c6318c], [0x318c6318], [0x2318c631], [0x6318c63],
    [0xc6318c6], [0x18c6318c], [0x318c6318], [0x2318c631], [0x6318c63], [0xc6318c6]],
   [[0x2108420], [0x4210840], [0x8421080], [0x10842100], [0x21084200], [0x2108401], [0x4210802],
    [0x8421004], [0x10842008], [0x21084010], [0x2108021], [0x4210042], [0x8420084],
    [0x10840108], [0x21080210], [0x2100421], [0x4200842], [0x8401084], [0x10802108],
    [0x21004210], [0x2008421], [0x4010842], [0x8021084], [0x10042108], [0x20084210], [0x108421],
    [0x210842], [0x421084], [0x842108], [0x1084210]],
   [[0x5200a10], [0x429021], [0x14802042], [0x10a4084], [0x12108108], [0x4090a10], [0x8520021],
    [0x10042842], [0x21480084], [0x10a508], [0x284052], [0xa408404], [0x810948], [0x29021010],
    [0x2042121], [0x24284040], [0x8008485], [0x10a10900], [0x20021214], [0x2942001],
    [0x21014802], [0x21010a4], [0x4252008], [0x8404290], [0x10848420], [0x21010242],
    [0x2121480], [0x424010a], [0x8485200], [0x10800429]],
   [[0x20094042], [0xa100484], [0x250908], [0x28401210], [0x842421], [0x21204042], [0x2009484],
    [0x4a10108], [0x8025210], [0x12840021], [0x25010a00], [0x1210a1], [0x14242002], [0x484284],
    [0x10908408], [0x1010a12], [0x2521020], [0x404204a], [0x9484080], [0x10008528], [0x4280250],
    [0x8428401], [0x10800942], [0x210a1004], [0x2102109], [0x4284810], [0x8408025],
    [0x10812840], [0x21020094], [0x214a100]]]

/-- The algebra $193_{1316}$ is representable: the table `ra193Table` is a representation on 30
points, which comes from a colouring of the group `Z3:2Z10`. -/
theorem representable_ra193 : Representable (ComplexAlgebra ra193) :=
  IntegralAtom.representable_of_fastTable 0x63e35039b1a463051135a1745041041 30
    ra193Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
