/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms2.S1N0
public import Solution.Counts.Atoms2.Symm1Nsymm0
public import Solution.Catalog.Atoms2.S1N0.RA0001
public import Solution.Catalog.Atoms2.S1N0.RA0002

/-!
# The catalog lists every algebra of type ⟨1, 1, 0⟩ exactly once

The listing has no repetition because each of its algebras is the least labelling of its
isomorphism class, for the number formed by the cycles of the columns of its table, and these
numbers increase along the listing. It is complete because it has as many entries as there are
isomorphism classes.
-/

public section

namespace RACatalog.S1N0

open Cslib Cslib.RelationAlgebra IntegralAtom

theorem cls_bijective : Function.Bijective cls :=
  IsoClass.bijective_of_least _
    [7]
    [0x69, 0xe9]
    (by
      refine .cons mask_ra1 ?_
      refine .cons mask_ra2 ?_
      exact .nil)
    (by decide +kernel) IsoClass.card_ofSymmNsymm_one_zero (by decide)

/-- Every finite integral relation algebra of type ⟨1, 1, 0⟩ is isomorphic to the algebras of
exactly one class of the catalog. -/
theorem existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 1)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 0) :
    ∃! i, ∃ (g : Set (Cycle (Fin 1) (Fin 0))) (h : LawfulAtomStructure (ofCycles g)),
      cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) :=
  IsoClass.existsUnique_of_bijective cls cls_bijective hA hs hn

end RACatalog.S1N0
