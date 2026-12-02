/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0

public section

namespace RACatalog

open Cslib Cslib.RelationAlgebra Cslib.RelationAlgebra.IntegralAtom

theorem S3N0.existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 3)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 0) :
    ∃! i, ∃ (g : Set (Cycle (Fin 3) (Fin 0))) (h : LawfulAtomStructure (ofCycles g)),
      S3N0.cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  sorry

end RACatalog
