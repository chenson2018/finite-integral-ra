/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0074
public import Solution.Theory.Distinct
public import Solution.Theory.Extension
public import Solution.Catalog.Atoms4.S1N1.RA0017
public import Solution.Catalog.Atoms2.S1N0.RA0002

/-!
# The integral relation algebra $74_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra74`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra74 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra74)⟩⟧ 0x18d9250de08a4109f2124a26c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $74_{1316}$ is representable: it is the extension, in the sense of Comer, of the
algebra number 17 of type ⟨1, 1, 1⟩ by the algebra number 2 of type ⟨1, 1, 0⟩, which are
representable. The lists give the atom of $74_{1316}$ of each of their atoms. -/
theorem representable_ra74 : Representable (ComplexAlgebra ra74) :=
  IntegralAtom.representable_of_extension
    S1N1.representable_ra17 S1N0.representable_ra2
    [0, 1, 3, 4] [0, 2]
    (by decide +kernel)

end RACatalog.S2N1
