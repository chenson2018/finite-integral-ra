/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1875
public import Solution.Theory.Chunks

/-!
# The refutation of $1875_{3013}$: the code of the algebra and its automorphisms
-/

@[expose] public section

namespace RACatalog.S4N0.RA1875

open Cslib.RelationAlgebra

/-- The code of the cycles of `ra1875`. -/
abbrev code : CycleCode := IntegralAtom.codeOf (inferInstance : LawfulAtomStructure ra1875)

/-- The automorphisms of the atoms that the refutation uses, each with its inverse. -/
def auts : List (List ℕ × List ℕ) :=
  [([0, 1, 2, 3, 4], [0, 1, 2, 3, 4]), ([0, 1, 2, 4, 3], [0, 1, 2, 4, 3])]

end RACatalog.S4N0.RA1875
