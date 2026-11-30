/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0062
public import Solution.Theory.Distinct
public import Solution.Theory.Extension
public import Solution.Catalog.Atoms3.S0N1.RA0003
public import Solution.Catalog.Atoms3.S2N0.RA0005

/-!
# The integral relation algebra $62_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra62`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra62 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra62)⟩⟧ 0x18c9050ce0824109b310423745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $62_{1316}$ is representable: it is the extension, in the sense of Comer, of the
algebra number 3 of type ⟨1, 0, 1⟩ by the algebra number 5 of type ⟨1, 2, 0⟩, which are
representable. The lists give the atom of $62_{1316}$ of each of their atoms. -/
theorem representable_ra62 : Representable (ComplexAlgebra ra62) :=
  IntegralAtom.representable_of_extension
    S0N1.representable_ra3 S2N0.representable_ra5
    [0, 3, 4] [0, 1, 2]
    (by decide +kernel)

end RACatalog.S2N1
