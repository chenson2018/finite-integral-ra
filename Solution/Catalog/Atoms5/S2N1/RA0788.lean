/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0788
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $788_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra788`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra788 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra788)⟩⟧ 0x1edab90dfa5c42a45c139cc0c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $788_{1316}$, a representation on 27 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra788Table : List (List (List ℕ)) :=
  [[[0x1fe], [0x1fd], [0x1fb], [0x1f7], [0x1ef], [0x1df], [0x1bf], [0x17f], [0xff], [0x3fc00],
    [0x3fa00], [0x3f600], [0x3ee00], [0x3de00], [0x3be00], [0x37e00], [0x2fe00], [0x1fe00],
    [0x7f80000], [0x7f40000], [0x7ec0000], [0x7dc0000], [0x7bc0000], [0x77c0000], [0x6fc0000],
    [0x5fc0000], [0x3fc0000]],
   [[0x40200], [0x80400], [0x100800], [0x201000], [0x402000], [0x804000], [0x1008000],
    [0x2010000], [0x4020000], [0x40001], [0x80002], [0x100004], [0x200008], [0x400010],
    [0x800020], [0x1000040], [0x2000080], [0x4000100], [0x201], [0x402], [0x804], [0x1008],
    [0x2010], [0x4020], [0x8040], [0x10080], [0x20100]],
   [[0x6c09c00], [0x5a12a00], [0x3624600], [0x618e200], [0x5155400], [0x30e3800], [0xdb1200],
    [0xb6a400], [0x6dc800], [0x13801b0], [0x2540168], [0x48c00d8], [0x1c40186], [0x2a80145],
    [0x47000c3], [0x6240036], [0x548002d], [0x390001b], [0x3604e], [0x2d095], [0x1b123],
    [0x30c71], [0x28aaa], [0x1871c], [0x6d89], [0x5b52], [0x36e4]],
   [[0x13b6000], [0x256d000], [0x48db000], [0x1c70c00], [0x2aa8a00], [0x4718600], [0x6246c00],
    [0x5485a00], [0x3903600], [0x6c0004e], [0x5a00095], [0x3600123], [0x6180071], [0x51400aa],
    [0x30c011c], [0xd80189], [0xb40152], [0x6c00e4], [0x9db0], [0x12b68], [0x246d8], [0xe386],
    [0x15545], [0x238c3], [0x31236], [0x2a42d], [0x1c81b]]]

/-- The algebra $788_{1316}$ is representable: the table `ra788Table` is a representation on 27
points, which comes from a colouring of the group `Z3xZ3xZ3`. -/
theorem representable_ra788 : Representable (ComplexAlgebra ra788) :=
  IntegralAtom.representable_of_fastTable 0x1edab90dfa5c42a45c139cc0c5041041 27
    ra788Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
