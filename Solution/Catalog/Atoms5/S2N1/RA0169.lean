/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0169
public import Solution.Theory.Distinct
public import Solution.Theory.Valuation

/-!
# The integral relation algebra $169_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra169`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra169 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra169)⟩⟧ 0x1afd350fe99a4519f3135a37c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $169_{1316}$ is representable on the sequences of digits modulo 9, indexed by the
integers, that vanish below some index: the atom of a pair of sequences that first differ at the
index `n` is in row `n % 2` of the table, in the column of the digit of the difference at `n`. -/
theorem representable_ra169 : Representable (ComplexAlgebra ra169) :=
  IntegralAtom.representable_of_valuation 2 9
    [[0, 1, 3, 4, 4, 3, 3, 4, 1],
     [0, 2, 2, 2, 2, 2, 2, 2, 2]]
    (by decide +kernel)

end RACatalog.S2N1
