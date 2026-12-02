/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1889
public import Solution.Theory.Chunks

/-!
# The refutation of $1889_{3013}$: the code of the algebra and its automorphisms
-/

@[expose] public section

namespace RACatalog.S4N0.RA1889

open Cslib.RelationAlgebra

/-- The code of the cycles of `ra1889`. -/
abbrev code : CycleCode := IntegralAtom.codeOf (inferInstance : LawfulAtomStructure ra1889)

/-- The automorphisms of the atoms that the refutation uses, each with its inverse. -/
def auts : List (List ℕ × List ℕ) :=
  [([0, 1, 2, 3, 4], [0, 1, 2, 3, 4]), ([0, 1, 2, 4, 3], [0, 1, 2, 4, 3]),
   ([0, 1, 3, 2, 4], [0, 1, 3, 2, 4]), ([0, 1, 3, 4, 2], [0, 1, 4, 2, 3]),
   ([0, 1, 4, 2, 3], [0, 1, 3, 4, 2]), ([0, 1, 4, 3, 2], [0, 1, 4, 3, 2])]

end RACatalog.S4N0.RA1889
