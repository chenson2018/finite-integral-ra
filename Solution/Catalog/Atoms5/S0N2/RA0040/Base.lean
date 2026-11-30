/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0040
public import Solution.Theory.Chunks

/-!
# The refutation of $40_{83}$: the code of the algebra and its automorphisms
-/

@[expose] public section

namespace RACatalog.S0N2.RA40

open Cslib.RelationAlgebra

/-- The code of the cycles of `ra40`. -/
abbrev code : CycleCode := IntegralAtom.codeOf (inferInstance : LawfulAtomStructure ra40)

/-- The automorphisms of the atoms that the refutation uses, each with its inverse. -/
def auts : List (List ℕ × List ℕ) :=
  [([0, 1, 2, 3, 4], [0, 1, 2, 3, 4]), ([0, 2, 1, 3, 4], [0, 2, 1, 3, 4])]

end RACatalog.S0N2.RA40
