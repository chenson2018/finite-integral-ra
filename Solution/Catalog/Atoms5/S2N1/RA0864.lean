/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0864
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $864_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra864`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra864 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra864)⟩⟧ 0x1edabd0dfa5e42a45c13dec6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $864_{1316}$, a representation on 27 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra864Table : List (List (List ℕ)) :=
  [[[0x7f8], [0x787800], [0x7878000], [0x1911811], [0x6446009], [0x30a3041], [0x4a0c821],
    [0xce0901], [0x231a081], [0x1649401], [0x41b4201], [0x40320ca], [0x86422a], [0x1048932],
    [0x2019452], [0x426344], [0x244d0c], [0x109ca4], [0x93294], [0x62404a2], [0x342050a],
    [0x1890342], [0x4908292], [0x26010cc], [0x430222c], [0x984134], [0x1480c54]],
   [[0x6], [0x5], [0x3], [0x88000], [0x220000], [0x410000], [0x140000], [0x1004000],
    [0x4001000], [0x2000800], [0x802000], [0x2000200], [0x4000100], [0x800400], [0x1000080],
    [0x80008], [0x400020], [0x200010], [0x100040], [0x8008], [0x40040], [0x20010], [0x10020],
    [0x2400], [0x4080], [0xa00], [0x1100]],
   [[0x7f800], [0x7800078], [0x780780], [0x20621a4], [0x8189c4], [0x404c614], [0x103160c],
    [0x20b262], [0xa4c62], [0x11611a], [0x44189a], [0x1ac1024], [0x350a014], [0x6294044],
    [0x4d2080c], [0x5310c02], [0x29a1082], [0x54c2202], [0x2e0c102], [0xc05251], [0x40828b1],
    [0x2105429], [0x1202949], [0x1128321], [0x20d0511], [0x44284c1], [0xa50289]],
   [[0x7f80000], [0x78780], [0x7878], [0x4604642], [0x1181622], [0xb0098a], [0x2482192],
    [0x611041c], [0x1c4021c], [0x48a00e4], [0x3208164], [0x50c511], [0x290cc1], [0x521289],
    [0x2c2321], [0x28410b1], [0x500a251], [0x2814149], [0x5020c29], [0x1132904], [0xa1d204],
    [0x444a884], [0x20e5404], [0x40d4812], [0xc29842], [0x125300a], [0x212e022]]]

/-- The algebra $864_{1316}$ is representable: the table `ra864Table` is a representation on 27
points, which is the association scheme number 395 of order 27 in the classification of Hanaki and
Miyamoto. -/
theorem representable_ra864 : Representable (ComplexAlgebra ra864) :=
  IntegralAtom.representable_of_fastTable 0x1edabd0dfa5e42a45c13dec6c5041041 27
    ra864Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
