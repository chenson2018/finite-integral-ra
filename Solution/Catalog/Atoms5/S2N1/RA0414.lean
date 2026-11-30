/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0414
public import Solution.Theory.Distinct

/-!
# The integral relation algebra $414_{1316}$
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra414`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra414 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra414)⟩⟧ 0x10c98d0ca0c6418dbf10c6f745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

end RACatalog.S2N1
