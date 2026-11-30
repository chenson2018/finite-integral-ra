/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0254
public import Solution.Theory.Distinct
public import Solution.Theory.Valuation

/-!
# The integral relation algebra $254_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra254`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra254 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra254)⟩⟧ 0x1fc5250c7dce451df7124e77c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $254_{3013}$ is representable on the sequences of digits modulo 6, indexed by the
integers, that vanish below some index: the atom of a pair of sequences that first differ at the
index `n` is in row `n % 2` of the table, in the column of the digit of the difference at `n`. -/
theorem representable_ra254 : Representable (ComplexAlgebra ra254) :=
  IntegralAtom.representable_of_valuation 2 6
    [[0, 1, 2, 3, 2, 1],
     [0, 4, 4, 4, 4, 4]]
    (by decide +kernel)

end RACatalog.S4N0
