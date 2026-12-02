/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0171
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $171_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra171`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra171 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra171)⟩⟧ 0x14105044c4c410536104c64c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $171_{3013}$, a representation on 24 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra171Table : List (List (List ℕ)) :=
  [[[0x554554], [0xaa8aa8], [0x551551], [0xaa2aa2], [0x545545], [0xa8aa8a], [0x515515],
    [0xa2aa2a], [0x455455], [0x8aa8aa], [0x155155], [0x2aa2aa], [0x554554], [0xaa8aa8],
    [0x551551], [0xaa2aa2], [0x545545], [0xa8aa8a], [0x515515], [0xa2aa2a], [0x455455],
    [0x8aa8aa], [0x155155], [0x2aa2aa]],
   [[0x8a08a], [0x441441], [0x228228], [0x105105], [0x8a08a0], [0x414414], [0x282282],
    [0x51051], [0xa08a08], [0x144144], [0x822822], [0x510510], [0x8a08a], [0x441441],
    [0x228228], [0x105105], [0x8a08a0], [0x414414], [0x282282], [0x51051], [0xa08a08],
    [0x144144], [0x822822], [0x510510]],
   [[0xa20a20], [0x114114], [0x882882], [0x450450], [0x20a20a], [0x141141], [0x828828],
    [0x504504], [0xa20a2], [0x411411], [0x288288], [0x45045], [0xa20a20], [0x114114],
    [0x882882], [0x450450], [0x20a20a], [0x141141], [0x828828], [0x504504], [0xa20a2],
    [0x411411], [0x288288], [0x45045]],
   [[0x1000], [0x2000], [0x4000], [0x8000], [0x10000], [0x20000], [0x40000], [0x80000],
    [0x100000], [0x200000], [0x400000], [0x800000], [0x1], [0x2], [0x4], [0x8], [0x10], [0x20],
    [0x40], [0x80], [0x100], [0x200], [0x400], [0x800]]]

/-- The algebra $171_{3013}$ is representable: the table `ra171Table` is a representation on 24
points, which comes from a colouring of the group `D24`. -/
theorem representable_ra171 : Representable (ComplexAlgebra ra171) :=
  IntegralAtom.representable_of_fastTable 0x14105044c4c410536104c64c5041041 24
    ra171Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
