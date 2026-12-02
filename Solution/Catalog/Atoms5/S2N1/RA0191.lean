/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0191
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $191_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra191`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra191 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra191)⟩⟧ 0x1eda350dfa1a422011135a1745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $191_{1316}$, a representation on 28 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra191Table : List (List (List ℕ)) :=
  [[[0x924a492], [0x2494925], [0x492924a], [0x9252494], [0x24a4929], [0x4949252], [0x92924a4],
    [0x2524949], [0x4a49292], [0x9492524], [0x2924a49], [0x5249492], [0xa492924], [0x4925249],
    [0x924a492], [0x2494925], [0x492924a], [0x9252494], [0x24a4929], [0x4949252], [0x92924a4],
    [0x2524949], [0x4a49292], [0x9492524], [0x2924a49], [0x5249492], [0xa492924], [0x4925249]],
   [[0x4000], [0x8000], [0x10000], [0x20000], [0x40000], [0x80000], [0x100000], [0x200000],
    [0x400000], [0x800000], [0x1000000], [0x2000000], [0x4000000], [0x8000000], [0x1], [0x2],
    [0x4], [0x8], [0x10], [0x20], [0x40], [0x80], [0x100], [0x200], [0x400], [0x800], [0x1000],
    [0x2000]],
   [[0x88194c], [0x1103298], [0x2206530], [0x440ca60], [0x88194c0], [0x1032981], [0x2065302],
    [0x40ca604], [0x8194c08], [0x329811], [0x653022], [0xca6044], [0x194c088], [0x3298110],
    [0x6530220], [0xca60440], [0x94c0881], [0x2981103], [0x5302206], [0xa60440c], [0x4c08819],
    [0x9811032], [0x3022065], [0x60440ca], [0xc088194], [0x8110329], [0x220653], [0x440ca6]],
   [[0x6530220], [0xca60440], [0x94c0881], [0x2981103], [0x5302206], [0xa60440c], [0x4c08819],
    [0x9811032], [0x3022065], [0x60440ca], [0xc088194], [0x8110329], [0x220653], [0x440ca6],
    [0x88194c], [0x1103298], [0x2206530], [0x440ca60], [0x88194c0], [0x1032981], [0x2065302],
    [0x40ca604], [0x8194c08], [0x329811], [0x653022], [0xca6044], [0x194c088], [0x3298110]]]

/-- The algebra $191_{1316}$ is representable: the table `ra191Table` is a representation on 28
points, which comes from a colouring of the group `Z28`. -/
theorem representable_ra191 : Representable (ComplexAlgebra ra191) :=
  IntegralAtom.representable_of_fastTable 0x1eda350dfa1a422011135a1745041041 28
    ra191Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
