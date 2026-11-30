/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms1.S0N0.RA0001

/-!
# The integral relation algebras of type ⟨1, 0, 0⟩

This module collects the 1 algebra of the catalog with 0 symmetric diversity atoms and
0 pairs of nonsymmetric atoms, and lists their isomorphism classes.
-/

@[expose] public section

namespace RACatalog.S0N0

open Cslib.RelationAlgebra IntegralAtom

/-- The isomorphism classes of the algebras of the catalog of type ⟨1, 0, 0⟩, in the order of
the catalog: `cls i` is the class of the algebra number `i + 1`. -/
def cls : Fin 1 → IsoClass.ofSymmNsymm 0 0 :=
  #v[⟦⟨_, (inferInstance : LawfulAtomStructure ra1)⟩⟧].get

end RACatalog.S0N0
