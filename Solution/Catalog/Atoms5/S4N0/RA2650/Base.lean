/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2650
public import Solution.Theory.Chunks

/-!
# The refutation of $2650_{3013}$: the code of the algebra and its automorphisms
-/

@[expose] public section

namespace RACatalog.S4N0.RA2650

open Cslib.RelationAlgebra

/-- The code of the cycles of `ra2650`. -/
abbrev code : CycleCode := IntegralAtom.codeOf (inferInstance : LawfulAtomStructure ra2650)

/-- The automorphisms of the atoms that the refutation uses, each with its inverse. -/
def auts : List (List ℕ × List ℕ) :=
  [([0, 1, 2, 3, 4], [0, 1, 2, 3, 4]), ([0, 3, 2, 4, 1], [0, 4, 2, 1, 3]),
   ([0, 4, 2, 1, 3], [0, 3, 2, 4, 1])]

end RACatalog.S4N0.RA2650
