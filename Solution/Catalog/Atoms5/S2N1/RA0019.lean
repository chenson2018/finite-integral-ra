/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0019
public import Solution.Theory.Distinct
public import Solution.Theory.Extension
public import Solution.Catalog.Atoms3.S2N0.RA0005
public import Solution.Catalog.Atoms3.S0N1.RA0003

/-!
# The integral relation algebra $19_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra19`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra19 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra19)⟩⟧ 0x18fc210fe10844103312083145041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $19_{1316}$ is representable: it is the extension, in the sense of Comer, of the
algebra number 5 of type ⟨1, 2, 0⟩ by the algebra number 3 of type ⟨1, 0, 1⟩, which are
representable. The lists give the atom of $19_{1316}$ of each of their atoms. -/
theorem representable_ra19 : Representable (ComplexAlgebra ra19) :=
  IntegralAtom.representable_of_extension
    S2N0.representable_ra5 S0N1.representable_ra3
    [0, 1, 2] [0, 3, 4]
    (by decide +kernel)

end RACatalog.S2N1
