/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0056
public import Solution.Theory.Distinct
public import Solution.Theory.Valuation

/-!
# The integral relation algebra $56_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra56`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra56 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra56)⟩⟧ 0x18fdad0fe1ce459def92ceff85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $56_{83}$ is representable on the sequences of digits modulo 15, indexed by the
integers, that vanish below some index: the atom of a pair of sequences that first differ at the
index `n` is in row `n % 1` of the table, in the column of the digit of the difference at `n`. -/
theorem representable_ra56 : Representable (ComplexAlgebra ra56) :=
  IntegralAtom.representable_of_valuation 1 15
    [[0, 1, 1, 3, 2, 1, 3, 1, 2, 4, 2, 1, 4, 2, 2]]
    (by decide +kernel)

end RACatalog.S0N2
