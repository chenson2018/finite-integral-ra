/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2922
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $2922_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2922`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2922 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2922)⟩⟧ 0x1bb3bd0b3fdc43bddd13dcd5c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $2922_{3013}$, a representation on 25 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra2922Table : List (List (List ℕ)) :=
  [[[0x1100072], [0x3000c5], [0x60018a], [0xc00314], [0x1800229], [0xe51], [0x18a3], [0x3146],
    [0x628c], [0x4538], [0x1ca20], [0x31460], [0x628c0], [0xc5180], [0x8a700], [0x394400],
    [0x628c00], [0xc51800], [0x18a3000], [0x114e000], [0x1288003], [0x518006], [0xa3000c],
    [0x1460018], [0x9c0011]],
   [[0xa80a80], [0x1409120], [0x912240], [0x12240a0], [0x540540], [0x101500a], [0x122414],
    [0x244809], [0x481412], [0x80a805], [0x2a0150], [0x448281], [0x890122], [0x1028244],
    [0x1500a8], [0x1402a02], [0x905024], [0x1202448], [0x504890], [0xa01501], [0x54054],
    [0xa0489], [0x48912], [0x91205], [0x2a02a]],
   [[0x436100], [0x864600], [0x10c0c20], [0x189840], [0x21b080], [0x6c2004], [0xc8c008],
    [0x1818410], [0x1130801], [0x361002], [0x1840086], [0x118010c], [0x308218], [0x610031],
    [0xc20043], [0x8010d8], [0x1002191], [0x104303], [0x200626], [0x40086c], [0x21b08],
    [0x43230], [0x86061], [0xc4c2], [0x10d84]],
   [[0x4940c], [0x92818], [0x2d011], [0x52403], [0xa4806], [0x928180], [0x1250300], [0x5a0220],
    [0xa48060], [0x14900c0], [0x503009], [0xa06012], [0x1404405], [0x900c0a], [0x1201814],
    [0x60125], [0xc024a], [0x880b4], [0x18149], [0x30292], [0xc024a0], [0x1804940], [0x1101680],
    [0x302920], [0x605240]]]

/-- The algebra $2922_{3013}$ is representable: the table `ra2922Table` is a representation on 25
points, which comes from a colouring of the group `Z5xZ5`. -/
theorem representable_ra2922 : Representable (ComplexAlgebra ra2922) :=
  IntegralAtom.representable_of_fastTable 0x1bb3bd0b3fdc43bddd13dcd5c5041041 25
    ra2922Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
