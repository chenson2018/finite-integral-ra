/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0444
public import Solution.Theory.Distinct
public import Solution.Theory.Valuation

/-!
# The integral relation algebra $444_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra444`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra444 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra444)⟩⟧ 0x18fdad0fe1ce459dff12cef7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $444_{1316}$ is representable on the sequences of digits modulo 10, indexed by the
integers, that vanish below some index: the atom of a pair of sequences that first differ at the
index `n` is in row `n % 1` of the table, in the column of the digit of the difference at `n`. -/
theorem representable_ra444 : Representable (ComplexAlgebra ra444) :=
  IntegralAtom.representable_of_valuation 1 10
    [[0, 1, 3, 2, 3, 1, 4, 2, 4, 1]]
    (by decide +kernel)

end RACatalog.S2N1
