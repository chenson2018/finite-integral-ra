/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1
public import Solution.Counts.Atoms4.Symm1Nsymm1
public import Solution.Catalog.Atoms4.S1N1.RA0001
public import Solution.Catalog.Atoms4.S1N1.RA0002
public import Solution.Catalog.Atoms4.S1N1.RA0003
public import Solution.Catalog.Atoms4.S1N1.RA0004
public import Solution.Catalog.Atoms4.S1N1.RA0005
public import Solution.Catalog.Atoms4.S1N1.RA0006
public import Solution.Catalog.Atoms4.S1N1.RA0007
public import Solution.Catalog.Atoms4.S1N1.RA0008
public import Solution.Catalog.Atoms4.S1N1.RA0009
public import Solution.Catalog.Atoms4.S1N1.RA0010
public import Solution.Catalog.Atoms4.S1N1.RA0011
public import Solution.Catalog.Atoms4.S1N1.RA0012
public import Solution.Catalog.Atoms4.S1N1.RA0013
public import Solution.Catalog.Atoms4.S1N1.RA0014
public import Solution.Catalog.Atoms4.S1N1.RA0015
public import Solution.Catalog.Atoms4.S1N1.RA0016
public import Solution.Catalog.Atoms4.S1N1.RA0017
public import Solution.Catalog.Atoms4.S1N1.RA0018
public import Solution.Catalog.Atoms4.S1N1.RA0019
public import Solution.Catalog.Atoms4.S1N1.RA0020
public import Solution.Catalog.Atoms4.S1N1.RA0021
public import Solution.Catalog.Atoms4.S1N1.RA0022
public import Solution.Catalog.Atoms4.S1N1.RA0023
public import Solution.Catalog.Atoms4.S1N1.RA0024
public import Solution.Catalog.Atoms4.S1N1.RA0025
public import Solution.Catalog.Atoms4.S1N1.RA0026
public import Solution.Catalog.Atoms4.S1N1.RA0027
public import Solution.Catalog.Atoms4.S1N1.RA0028
public import Solution.Catalog.Atoms4.S1N1.RA0029
public import Solution.Catalog.Atoms4.S1N1.RA0030
public import Solution.Catalog.Atoms4.S1N1.RA0031
public import Solution.Catalog.Atoms4.S1N1.RA0032
public import Solution.Catalog.Atoms4.S1N1.RA0033
public import Solution.Catalog.Atoms4.S1N1.RA0034
public import Solution.Catalog.Atoms4.S1N1.RA0035
public import Solution.Catalog.Atoms4.S1N1.RA0036
public import Solution.Catalog.Atoms4.S1N1.RA0037

/-!
# The catalog lists every algebra of type ⟨1, 1, 1⟩ exactly once

The listing has no repetition because each of its algebras is the least labelling of its
isomorphism class, for the number formed by the cycles of the columns of its table, and these
numbers increase along the listing. It is complete because it has as many entries as there are
isomorphism classes.
-/

public section

namespace RACatalog.S1N1

open Cslib Cslib.RelationAlgebra IntegralAtom

theorem cls_bijective : Function.Bijective cls :=
  IsoClass.bijective_of_least _
    [21, 42, 43, 26, 38, 37, 41]
    [0x8f88f44484128421, 0x8f88f44484328421, 0x4388384484128421, 0x4388384484328421,
     0xcf88fc4484128421, 0xcf88fc4484328421, 0x8d28d42422d28421, 0x8d28d42422f28421,
     0x4128182422d28421, 0x4128182422f28421, 0xcd28dc2422d28421, 0xcd28dc2422f28421,
     0x8da8f42426f28421, 0x8fa8f464a6d28421, 0x8fa8f464a6f28421, 0xcfa8fc64a6d28421,
     0xcfa8fc64a6f28421, 0x2148128448128421, 0xed48de8448128421, 0x23c832c4cc328421,
     0xafc8f6c4cc328421, 0xefc8fec4cc328421, 0xad68d6a46ad28421, 0xad68d6a46af28421,
     0xed68dea46ad28421, 0xed68dea46af28421, 0xade8f6a46ed28421, 0xade8f6a46ef28421,
     0xede8fea46ed28421, 0xede8fea46ef28421, 0x23e832e4eef28421, 0xafe8f6e4eed28421,
     0xafe8f6e4eef28421, 0x63e83ae4eed28421, 0x63e83ae4eef28421, 0xefe8fee4eed28421,
     0xefe8fee4eef28421]
    (by
      refine .cons mask_ra1 ?_
      refine .cons mask_ra2 ?_
      refine .cons mask_ra3 ?_
      refine .cons mask_ra4 ?_
      refine .cons mask_ra5 ?_
      refine .cons mask_ra6 ?_
      refine .cons mask_ra7 ?_
      refine .cons mask_ra8 ?_
      refine .cons mask_ra9 ?_
      refine .cons mask_ra10 ?_
      refine .cons mask_ra11 ?_
      refine .cons mask_ra12 ?_
      refine .cons mask_ra13 ?_
      refine .cons mask_ra14 ?_
      refine .cons mask_ra15 ?_
      refine .cons mask_ra16 ?_
      refine .cons mask_ra17 ?_
      refine .cons mask_ra18 ?_
      refine .cons mask_ra19 ?_
      refine .cons mask_ra20 ?_
      refine .cons mask_ra21 ?_
      refine .cons mask_ra22 ?_
      refine .cons mask_ra23 ?_
      refine .cons mask_ra24 ?_
      refine .cons mask_ra25 ?_
      refine .cons mask_ra26 ?_
      refine .cons mask_ra27 ?_
      refine .cons mask_ra28 ?_
      refine .cons mask_ra29 ?_
      refine .cons mask_ra30 ?_
      refine .cons mask_ra31 ?_
      refine .cons mask_ra32 ?_
      refine .cons mask_ra33 ?_
      refine .cons mask_ra34 ?_
      refine .cons mask_ra35 ?_
      refine .cons mask_ra36 ?_
      refine .cons mask_ra37 ?_
      exact .nil)
    (by decide +kernel) IsoClass.card_ofSymmNsymm_one_one (by decide)

/-- Every finite integral relation algebra of type ⟨1, 1, 1⟩ is isomorphic to the algebras of
exactly one class of the catalog. -/
theorem existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 1)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 1) :
    ∃! i, ∃ (g : Set (Cycle (Fin 1) (Fin 1))) (h : LawfulAtomStructure (ofCycles g)),
      cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) :=
  IsoClass.existsUnique_of_bijective cls cls_bijective hA hs hn

end RACatalog.S1N1
