/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S0N1
public import Solution.Counts.Atoms3.Symm0Nsymm1
public import Solution.Catalog.Atoms3.S0N1.RA0001
public import Solution.Catalog.Atoms3.S0N1.RA0002
public import Solution.Catalog.Atoms3.S0N1.RA0003

/-!
# The catalog lists every algebra of type ⟨1, 0, 1⟩ exactly once

The listing has no repetition because each of its algebras is the least labelling of its
isomorphism class, for the number formed by the cycles of the columns of its table, and these
numbers increase along the listing. It is complete because it has as many entries as there are
isomorphism classes.
-/

public section

namespace RACatalog.S0N1

open Cslib Cslib.RelationAlgebra IntegralAtom

theorem cls_bijective : Function.Bijective cls :=
  IsoClass.bijective_of_least _
    [13, 14]
    [0x4f3a511, 0x230c511, 0x6f3e511]
    (by
      refine .cons mask_ra1 ?_
      refine .cons mask_ra2 ?_
      refine .cons mask_ra3 ?_
      exact .nil)
    (by decide +kernel) IsoClass.card_ofSymmNsymm_zero_one (by decide)

/-- Every finite integral relation algebra of type ⟨1, 0, 1⟩ is isomorphic to the algebras of
exactly one class of the catalog. -/
theorem existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 0)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 1) :
    ∃! i, ∃ (g : Set (Cycle (Fin 0) (Fin 1))) (h : LawfulAtomStructure (ofCycles g)),
      cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) :=
  IsoClass.existsUnique_of_bijective cls cls_bijective hA hs hn

end RACatalog.S0N1
