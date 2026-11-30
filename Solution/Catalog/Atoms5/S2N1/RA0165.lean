/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0165
public import Solution.Theory.Distinct
public import Solution.Theory.Valuation

/-!
# The integral relation algebra $165_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra165`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra165 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra165)⟩⟧ 0x12fd350fa99a4519f3135a37c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $165_{1316}$ is representable on the sequences of digits modulo 4, indexed by the
integers, that vanish below some index: the atom of a pair of sequences that first differ at the
index `n` is in row `n % 2` of the table, in the column of the digit of the difference at `n`. -/
theorem representable_ra165 : Representable (ComplexAlgebra ra165) :=
  IntegralAtom.representable_of_valuation 2 4
    [[0, 2, 2, 2],
     [0, 3, 1, 4]]
    (by decide +kernel)

end RACatalog.S2N1
