/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0243
public import Solution.Theory.Distinct
public import Solution.Theory.Extension
public import Solution.Catalog.Atoms2.S1N0.RA0002
public import Solution.Catalog.Atoms4.S3N0.RA0062

/-!
# The integral relation algebra $243_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra243`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra243 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra243)⟩⟧ 0x114105045dce411db7104e7745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $243_{3013}$ is representable: it is the extension, in the sense of Comer, of the
algebra number 2 of type ⟨1, 1, 0⟩ by the algebra number 62 of type ⟨1, 3, 0⟩, which are
representable. The lists give the atom of $243_{3013}$ of each of their atoms. -/
theorem representable_ra243 : Representable (ComplexAlgebra ra243) :=
  IntegralAtom.representable_of_extension
    S1N0.representable_ra2 S3N0.representable_ra62
    [0, 4] [0, 1, 2, 3]
    (by decide +kernel)

end RACatalog.S4N0
