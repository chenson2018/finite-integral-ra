/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA3009
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $3009_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra3009`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra3009 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra3009)⟩⟧ 0xff7bd0f5fde47bdbf13def745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $3009_{3013}$, a representation on 41 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra3009Table : List (List (List ℕ)) :=
  [[[0x12082850412], [0x41050a0825], [0x820a14104a], [0x10414282094], [0x828504129],
    [0x1050a08252], [0x20a14104a4], [0x4142820948], [0x8285041290], [0x1050a082520],
    [0xa14104a41], [0x1428209482], [0x2850412904], [0x50a0825208], [0xa14104a410],
    [0x14282094820], [0x8504129041], [0x10a08252082], [0x14104a4105], [0x282094820a],
    [0x5041290414], [0xa082520828], [0x14104a41050], [0x82094820a1], [0x10412904142],
    [0x825208285], [0x104a41050a], [0x2094820a14], [0x4129041428], [0x8252082850],
    [0x104a41050a0], [0x94820a141], [0x1290414282], [0x2520828504], [0x4a41050a08],
    [0x94820a1410], [0x12904142820], [0x5208285041], [0xa41050a082], [0x14820a14104],
    [0x9041428209]],
   [[0x80d4ac040], [0x101a958080], [0x20352b0100], [0x406a560200], [0x80d4ac0400],
    [0x101a9580800], [0x352b01001], [0x6a5602002], [0xd4ac04004], [0x1a95808008],
    [0x352b010010], [0x6a56020020], [0xd4ac040040], [0x1a958080080], [0x152b0100101],
    [0xa560200203], [0x14ac0400406], [0x958080080d], [0x12b0100101a], [0x5602002035],
    [0xac0400406a], [0x158080080d4], [0xb0100101a9], [0x16020020352], [0xc0400406a5],
    [0x18080080d4a], [0x10100101a95], [0x20020352b], [0x400406a56], [0x80080d4ac],
    [0x100101a958], [0x20020352b0], [0x400406a560], [0x80080d4ac0], [0x100101a9580],
    [0x20352b01], [0x406a5602], [0x80d4ac04], [0x101a95808], [0x20352b010], [0x406a56020]],
   [[0x9300300324], [0x12600600648], [0x4c00c00c91], [0x9801801922], [0x13003003244],
    [0x6006006489], [0xc00c00c912], [0x18018019224], [0x10030032449], [0x60064893],
    [0xc00c9126], [0x18019224c], [0x300324498], [0x600648930], [0xc00c91260], [0x18019224c0],
    [0x3003244980], [0x6006489300], [0xc00c912600], [0x18019224c00], [0x10032449801],
    [0x64893003], [0xc9126006], [0x19224c00c], [0x324498018], [0x648930030], [0xc91260060],
    [0x19224c00c0], [0x3244980180], [0x6489300300], [0xc912600600], [0x19224c00c00],
    [0x12449801801], [0x4893003003], [0x9126006006], [0x1224c00c00c], [0x4498018019],
    [0x8930030032], [0x11260060064], [0x24c00c00c9], [0x4980180192]],
   [[0x4470003888], [0x88e0007110], [0x111c000e220], [0x238001c441], [0x4700038882],
    [0x8e00071104], [0x11c000e2208], [0x38001c4411], [0x7000388822], [0xe000711044],
    [0x1c000e22088], [0x18001c44111], [0x10003888223], [0x7110447], [0xe22088e], [0x1c44111c],
    [0x38882238], [0x71104470], [0xe22088e0], [0x1c44111c0], [0x388822380], [0x711044700],
    [0xe22088e00], [0x1c44111c00], [0x3888223800], [0x7110447000], [0xe22088e000],
    [0x1c44111c000], [0x18882238001], [0x11104470003], [0x22088e0007], [0x44111c000e],
    [0x882238001c], [0x11044700038], [0x2088e00071], [0x4111c000e2], [0x82238001c4],
    [0x10447000388], [0x88e000711], [0x111c000e22], [0x2238001c44]]]

/-- The algebra $3009_{3013}$ is representable: the table `ra3009Table` is a representation on 41
points, which comes from a colouring of the group `Z41`. -/
theorem representable_ra3009 : Representable (ComplexAlgebra ra3009) :=
  IntegralAtom.representable_of_fastTable 0xff7bd0f5fde47bdbf13def745041041 41
    ra3009Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
