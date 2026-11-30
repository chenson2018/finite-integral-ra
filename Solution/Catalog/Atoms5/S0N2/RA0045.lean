/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0045
public import Solution.Theory.Distinct
public import Solution.Theory.Valuation

/-!
# The integral relation algebra $45_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra45`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra45 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra45)⟩⟧ 0x18fd250fe18a45186f924af985041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $45_{83}$ is representable on the sequences of digits modulo 3, indexed by the
integers, that vanish below some index: the atom of a pair of sequences that first differ at the
index `n` is in row `n % 2` of the table, in the column of the digit of the difference at `n`. -/
theorem representable_ra45 : Representable (ComplexAlgebra ra45) :=
  IntegralAtom.representable_of_valuation 2 3
    [[0, 1, 2],
     [0, 3, 4]]
    (by decide +kernel)

end RACatalog.S0N2
