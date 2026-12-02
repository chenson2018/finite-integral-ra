/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0086
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $86_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra86`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra86 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra86)⟩⟧ 0x23c31038918441011131811c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $86_{1316}$, a representation on 24 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra86Table : List (List (List ℕ)) :=
  [[[0x554554], [0xaa8aa8], [0x551551], [0xaa2aa2], [0x545545], [0xa8aa8a], [0x515515],
    [0xa2aa2a], [0x455455], [0x8aa8aa], [0x155155], [0x2aa2aa], [0x554554], [0xaa8aa8],
    [0x551551], [0xaa2aa2], [0x545545], [0xa8aa8a], [0x515515], [0xa2aa2a], [0x455455],
    [0x8aa8aa], [0x155155], [0x2aa2aa]],
   [[0x1000], [0x2000], [0x4000], [0x8000], [0x10000], [0x20000], [0x40000], [0x80000],
    [0x100000], [0x200000], [0x400000], [0x800000], [0x1], [0x2], [0x4], [0x8], [0x10], [0x20],
    [0x40], [0x80], [0x100], [0x200], [0x400], [0x800]],
   [[0x8a08a], [0x114114], [0x228228], [0x450450], [0x8a08a0], [0x141141], [0x282282],
    [0x504504], [0xa08a08], [0x411411], [0x822822], [0x45045], [0x8a08a], [0x114114],
    [0x228228], [0x450450], [0x8a08a0], [0x141141], [0x282282], [0x504504], [0xa08a08],
    [0x411411], [0x822822], [0x45045]],
   [[0xa20a20], [0x441441], [0x882882], [0x105105], [0x20a20a], [0x414414], [0x828828],
    [0x51051], [0xa20a2], [0x144144], [0x288288], [0x510510], [0xa20a20], [0x441441],
    [0x882882], [0x105105], [0x20a20a], [0x414414], [0x828828], [0x51051], [0xa20a2],
    [0x144144], [0x288288], [0x510510]]]

/-- The algebra $86_{1316}$ is representable: the table `ra86Table` is a representation on 24
points, which comes from a colouring of the group `Z24`. -/
theorem representable_ra86 : Representable (ComplexAlgebra ra86) :=
  IntegralAtom.representable_of_fastTable 0x23c31038918441011131811c5041041 24
    ra86Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
