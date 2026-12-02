/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0173
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $173_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra173`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra173 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra173)⟩⟧ 0x1eda310dfa18422011131811c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $173_{1316}$, a representation on 24 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra173Table : List (List (List ℕ)) :=
  [[[0x110110], [0x220220], [0x440440], [0x880880], [0x101101], [0x202202], [0x404404],
    [0x808808], [0x11011], [0x22022], [0x44044], [0x88088], [0x110110], [0x220220], [0x440440],
    [0x880880], [0x101101], [0x202202], [0x404404], [0x808808], [0x11011], [0x22022], [0x44044],
    [0x88088]],
   [[0x1000], [0x2000], [0x4000], [0x8000], [0x10000], [0x20000], [0x40000], [0x80000],
    [0x100000], [0x200000], [0x400000], [0x800000], [0x1], [0x2], [0x4], [0x8], [0x10], [0x20],
    [0x40], [0x80], [0x100], [0x200], [0x400], [0x800]],
   [[0x40eae], [0x81d5c], [0x103ab8], [0x207570], [0x40eae0], [0x81d5c0], [0x3ab81], [0x75702],
    [0xeae04], [0x1d5c08], [0x3ab810], [0x757020], [0xeae040], [0xd5c081], [0xab8103],
    [0x570207], [0xae040e], [0x5c081d], [0xb8103a], [0x702075], [0xe040ea], [0xc081d5],
    [0x8103ab], [0x20757]],
   [[0xeae040], [0xd5c081], [0xab8103], [0x570207], [0xae040e], [0x5c081d], [0xb8103a],
    [0x702075], [0xe040ea], [0xc081d5], [0x8103ab], [0x20757], [0x40eae], [0x81d5c], [0x103ab8],
    [0x207570], [0x40eae0], [0x81d5c0], [0x3ab81], [0x75702], [0xeae04], [0x1d5c08], [0x3ab810],
    [0x757020]]]

/-- The algebra $173_{1316}$ is representable: the table `ra173Table` is a representation on 24
points, which comes from a colouring of the group `Z24`. -/
theorem representable_ra173 : Representable (ComplexAlgebra ra173) :=
  IntegralAtom.representable_of_fastTable 0x1eda310dfa18422011131811c5041041 24
    ra173Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
