/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0262
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $262_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra262`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra262 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra262)⟩⟧ 0x19818d08244641851c10c6c645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $262_{3013}$, a representation on 24 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra262Table : List (List (List ℕ)) :=
  [[[0x8a2aa], [0x551441], [0x228aa8], [0x545105], [0x8a2aa0], [0x514415], [0x28aa82],
    [0x451055], [0xa2aa08], [0x144155], [0x8aa822], [0x510554], [0x2aa08a], [0x441551],
    [0xaa8228], [0x105545], [0xaa08a2], [0x415514], [0xa8228a], [0x55451], [0xa08a2a],
    [0x155144], [0x8228aa], [0x554510]],
   [[0xa20800], [0x4114], [0x882002], [0x10450], [0x20800a], [0x41140], [0x820028], [0x104500],
    [0x800a2], [0x411400], [0x200288], [0x45001], [0x800a20], [0x114004], [0x2882], [0x450010],
    [0xa208], [0x140041], [0x28820], [0x500104], [0xa2080], [0x400411], [0x288200], [0x1045]],
   [[0x10100], [0x20200], [0x40400], [0x80800], [0x101000], [0x202000], [0x404000], [0x808000],
    [0x10001], [0x20002], [0x40004], [0x80008], [0x100010], [0x200020], [0x400040], [0x800080],
    [0x101], [0x202], [0x404], [0x808], [0x1010], [0x2020], [0x4040], [0x8080]],
   [[0x545454], [0xa8a8a8], [0x515151], [0xa2a2a2], [0x454545], [0x8a8a8a], [0x151515],
    [0x2a2a2a], [0x545454], [0xa8a8a8], [0x515151], [0xa2a2a2], [0x454545], [0x8a8a8a],
    [0x151515], [0x2a2a2a], [0x545454], [0xa8a8a8], [0x515151], [0xa2a2a2], [0x454545],
    [0x8a8a8a], [0x151515], [0x2a2a2a]]]

/-- The algebra $262_{3013}$ is representable: the table `ra262Table` is a representation on 24
points, which comes from a colouring of the group `D24`. -/
theorem representable_ra262 : Representable (ComplexAlgebra ra262) :=
  IntegralAtom.representable_of_fastTable 0x19818d08244641851c10c6c645041041 24
    ra262Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
