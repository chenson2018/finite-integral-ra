/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0037
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $37_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra37`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra37 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra37)⟩⟧ 0xefe8fee4eef28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $37_{37}$, a representation on 21 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra37Table : List (List (List ℕ)) :=
  [[[0x6281e], [0x503a5], [0x95843], [0x1140f1], [0x81d29], [0xac21a], [0xa078c], [0xe94a],
    [0x1610d2], [0x103c62], [0x74a50], [0x108695], [0x1e314], [0x1a5281], [0x434ac], [0xf18a0],
    [0x12940e], [0x1a561], [0x18c503], [0x14a074], [0xd2b08]],
   [[0x180360], [0xab040], [0x22630], [0x1b06], [0x158202], [0x113180], [0xd830], [0xc1015],
    [0x98c04], [0x6c180], [0x80ab], [0xc6022], [0x160c01], [0x40558], [0x30113], [0x10600d],
    [0x2ac1], [0x180898], [0x3006c], [0x15608], [0x44c6]],
   [[0x1d480], [0x104c18], [0x148188], [0xea400], [0x260c4], [0x40c45], [0x152003], [0x130620],
    [0x6229], [0x9001d], [0x183104], [0x31148], [0x800ea], [0x18826], [0x188a40], [0x752],
    [0xc4130], [0x45206], [0x3a90], [0x20983], [0x29031]]]

/-- The algebra $37_{37}$ is representable: the table `ra37Table` is a representation on 21 points,
which comes from a colouring of the group `Z7:Z3`. -/
theorem representable_ra37 : Representable (ComplexAlgebra ra37) :=
  IntegralAtom.representable_of_fastTable 0xefe8fee4eef28421 21
    ra37Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S1N1
