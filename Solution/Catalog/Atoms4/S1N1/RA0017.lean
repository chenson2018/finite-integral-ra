/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0017
public import Solution.Theory.Distinct
public import Solution.Theory.Valuation

/-!
# The integral relation algebra $17_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra17`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra17 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra17)⟩⟧ 0xcfa8fc64a6f28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $17_{37}$ is representable on the sequences of digits modulo 3, indexed by the
integers, that vanish below some index: the atom of a pair of sequences that first differ at the
index `n` is in row `n % 2` of the table, in the column of the digit of the difference at `n`. -/
theorem representable_ra17 : Representable (ComplexAlgebra ra17) :=
  IntegralAtom.representable_of_valuation 2 3
    [[0, 1, 1],
     [0, 2, 3]]
    (by decide +kernel)

end RACatalog.S1N1
