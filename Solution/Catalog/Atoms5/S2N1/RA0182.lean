/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0182
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $182_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra182`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra182 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra182)⟩⟧ 0x63e31039b18463073131831c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $182_{1316}$, a representation on 24 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra182Table : List (List (List ℕ)) :=
  [[[0x504414], [0xa08828], [0x411051], [0x8220a2], [0x44145], [0x8828a], [0x110514],
    [0x220a28], [0x441450], [0x8828a0], [0x105141], [0x20a282], [0x414504], [0x828a08],
    [0x51411], [0xa2822], [0x145044], [0x28a088], [0x514110], [0xa28220], [0x450441],
    [0x8a0882], [0x141105], [0x28220a]],
   [[0x51140], [0xa2280], [0x144500], [0x288a00], [0x511400], [0xa22800], [0x445001],
    [0x88a002], [0x114005], [0x22800a], [0x450014], [0x8a0028], [0x140051], [0x2800a2],
    [0x500144], [0xa00288], [0x400511], [0x800a22], [0x1445], [0x288a], [0x5114], [0xa228],
    [0x14450], [0x288a0]],
   [[0x22aa], [0x4554], [0x8aa8], [0x11550], [0x22aa0], [0x45540], [0x8aa80], [0x115500],
    [0x22aa00], [0x455400], [0x8aa800], [0x155001], [0x2aa002], [0x554004], [0xaa8008],
    [0x550011], [0xaa0022], [0x540045], [0xa8008a], [0x500115], [0xa0022a], [0x400455],
    [0x8008aa], [0x1155]],
   [[0xaa8800], [0x551001], [0xaa2002], [0x544005], [0xa8800a], [0x510015], [0xa2002a],
    [0x440055], [0x8800aa], [0x100155], [0x2002aa], [0x400554], [0x800aa8], [0x1551], [0x2aa2],
    [0x5544], [0xaa88], [0x15510], [0x2aa20], [0x55440], [0xaa880], [0x155100], [0x2aa200],
    [0x554400]]]

/-- The algebra $182_{1316}$ is representable: the table `ra182Table` is a representation on 24
points, which comes from a colouring of the group `Z24`. -/
theorem representable_ra182 : Representable (ComplexAlgebra ra182) :=
  IntegralAtom.representable_of_fastTable 0x63e31039b18463073131831c5041041 24
    ra182Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
