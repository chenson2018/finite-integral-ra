/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0031
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $31_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra31`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra31 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra31)⟩⟧ 0x926827e46ef28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $31_{65}$, a representation on 21 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra31Table : List (List (List ℕ)) :=
  [[[0x17927a], [0xf24f5], [0x1e49ea], [0x1c93d5], [0x1927ab], [0x124f57], [0x49eaf], [0x93d5e],
    [0x127abc], [0x4f579], [0x9eaf2], [0x13d5e4], [0x7abc9], [0xf5792], [0x1eaf24], [0x1d5e49],
    [0x1abc93], [0x157927], [0xaf24f], [0x15e49e], [0xbc93d]],
   [[0x82d04], [0x105a08], [0xb411], [0x16822], [0x2d044], [0x5a088], [0xb4110], [0x168220],
    [0xd0441], [0x1a0882], [0x141105], [0x8220b], [0x104416], [0x882d], [0x1105a], [0x220b4],
    [0x44168], [0x882d0], [0x1105a0], [0x20b41], [0x41682]],
   [[0x4080], [0x8100], [0x10200], [0x20400], [0x40800], [0x81000], [0x102000], [0x4001],
    [0x8002], [0x10004], [0x20008], [0x40010], [0x80020], [0x100040], [0x81], [0x102], [0x204],
    [0x408], [0x810], [0x1020], [0x2040]]]

/-- The algebra $31_{65}$ is representable: the table `ra31Table` is a representation on 21 points,
which comes from a colouring of the group `Z21`. -/
theorem representable_ra31 : Representable (ComplexAlgebra ra31) :=
  IntegralAtom.representable_of_fastTable 0x926827e46ef28421 21
    ra31Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
