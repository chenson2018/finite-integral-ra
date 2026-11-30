/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1311
public import Solution.Theory.Chunks

/-!
# The refutation of $1311_{1316}$: the code of the algebra and its automorphisms
-/

@[expose] public section

namespace RACatalog.S2N1.RA1311

open Cslib.RelationAlgebra

/-- The code of the cycles of `ra1311`. -/
abbrev code : CycleCode := IntegralAtom.codeOf (inferInstance : LawfulAtomStructure ra1311)

/-- The automorphisms of the atoms that the refutation uses, each with its inverse. -/
def auts : List (List ℕ × List ℕ) :=
  [([0, 1, 2, 3, 4], [0, 1, 2, 3, 4]), ([0, 1, 2, 4, 3], [0, 1, 2, 4, 3]),
   ([0, 2, 1, 3, 4], [0, 2, 1, 3, 4]), ([0, 2, 1, 4, 3], [0, 2, 1, 4, 3])]

end RACatalog.S2N1.RA1311
