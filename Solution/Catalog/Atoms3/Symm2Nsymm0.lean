/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S2N0
public import Solution.Counts.Atoms3.Symm2Nsymm0
public import Solution.Catalog.Atoms3.S2N0.RA0001
public import Solution.Catalog.Atoms3.S2N0.RA0002
public import Solution.Catalog.Atoms3.S2N0.RA0003
public import Solution.Catalog.Atoms3.S2N0.RA0004
public import Solution.Catalog.Atoms3.S2N0.RA0005
public import Solution.Catalog.Atoms3.S2N0.RA0006
public import Solution.Catalog.Atoms3.S2N0.RA0007

/-!
# The catalog lists every algebra of type ⟨1, 2, 0⟩ exactly once

The listing has no repetition because each of its algebras is the least labelling of its
isomorphism class, for the number formed by the cycles of the columns of its table, and these
numbers increase along the listing. It is complete because it has as many entries as there are
isomorphism classes.
-/

public section

namespace RACatalog.S2N0

open Cslib Cslib.RelationAlgebra IntegralAtom

theorem cls_bijective : Function.Bijective cls :=
  IsoClass.bijective_of_least _
    [13, 26, 17, 22]
    [0x3921511, 0x3923511, 0x7921511, 0x7923511, 0x3d35511, 0x3d37511, 0x7d37511]
    (by
      refine .cons mask_ra1 ?_
      refine .cons mask_ra2 ?_
      refine .cons mask_ra3 ?_
      refine .cons mask_ra4 ?_
      refine .cons mask_ra5 ?_
      refine .cons mask_ra6 ?_
      refine .cons mask_ra7 ?_
      exact .nil)
    (by decide +kernel) IsoClass.card_ofSymmNsymm_two_zero (by decide)

/-- Every finite integral relation algebra of type ⟨1, 2, 0⟩ is isomorphic to the algebras of
exactly one class of the catalog. -/
theorem existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 2)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 0) :
    ∃! i, ∃ (g : Set (Cycle (Fin 2) (Fin 0))) (h : LawfulAtomStructure (ofCycles g)),
      cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) :=
  IsoClass.existsUnique_of_bijective cls cls_bijective hA hs hn

end RACatalog.S2N0
