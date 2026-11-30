/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0
public import Solution.Counts.Atoms4.Symm3Nsymm0
public import Solution.Catalog.Atoms4.S3N0.RA0001
public import Solution.Catalog.Atoms4.S3N0.RA0002
public import Solution.Catalog.Atoms4.S3N0.RA0003
public import Solution.Catalog.Atoms4.S3N0.RA0004
public import Solution.Catalog.Atoms4.S3N0.RA0005
public import Solution.Catalog.Atoms4.S3N0.RA0006
public import Solution.Catalog.Atoms4.S3N0.RA0007
public import Solution.Catalog.Atoms4.S3N0.RA0008
public import Solution.Catalog.Atoms4.S3N0.RA0009
public import Solution.Catalog.Atoms4.S3N0.RA0010
public import Solution.Catalog.Atoms4.S3N0.RA0011
public import Solution.Catalog.Atoms4.S3N0.RA0012
public import Solution.Catalog.Atoms4.S3N0.RA0013
public import Solution.Catalog.Atoms4.S3N0.RA0014
public import Solution.Catalog.Atoms4.S3N0.RA0015
public import Solution.Catalog.Atoms4.S3N0.RA0016
public import Solution.Catalog.Atoms4.S3N0.RA0017
public import Solution.Catalog.Atoms4.S3N0.RA0018
public import Solution.Catalog.Atoms4.S3N0.RA0019
public import Solution.Catalog.Atoms4.S3N0.RA0020
public import Solution.Catalog.Atoms4.S3N0.RA0021
public import Solution.Catalog.Atoms4.S3N0.RA0022
public import Solution.Catalog.Atoms4.S3N0.RA0023
public import Solution.Catalog.Atoms4.S3N0.RA0024
public import Solution.Catalog.Atoms4.S3N0.RA0025
public import Solution.Catalog.Atoms4.S3N0.RA0026
public import Solution.Catalog.Atoms4.S3N0.RA0027
public import Solution.Catalog.Atoms4.S3N0.RA0028
public import Solution.Catalog.Atoms4.S3N0.RA0029
public import Solution.Catalog.Atoms4.S3N0.RA0030
public import Solution.Catalog.Atoms4.S3N0.RA0031
public import Solution.Catalog.Atoms4.S3N0.RA0032
public import Solution.Catalog.Atoms4.S3N0.RA0033
public import Solution.Catalog.Atoms4.S3N0.RA0034
public import Solution.Catalog.Atoms4.S3N0.RA0035
public import Solution.Catalog.Atoms4.S3N0.RA0036
public import Solution.Catalog.Atoms4.S3N0.RA0037
public import Solution.Catalog.Atoms4.S3N0.RA0038
public import Solution.Catalog.Atoms4.S3N0.RA0039
public import Solution.Catalog.Atoms4.S3N0.RA0040
public import Solution.Catalog.Atoms4.S3N0.RA0041
public import Solution.Catalog.Atoms4.S3N0.RA0042
public import Solution.Catalog.Atoms4.S3N0.RA0043
public import Solution.Catalog.Atoms4.S3N0.RA0044
public import Solution.Catalog.Atoms4.S3N0.RA0045
public import Solution.Catalog.Atoms4.S3N0.RA0046
public import Solution.Catalog.Atoms4.S3N0.RA0047
public import Solution.Catalog.Atoms4.S3N0.RA0048
public import Solution.Catalog.Atoms4.S3N0.RA0049
public import Solution.Catalog.Atoms4.S3N0.RA0050
public import Solution.Catalog.Atoms4.S3N0.RA0051
public import Solution.Catalog.Atoms4.S3N0.RA0052
public import Solution.Catalog.Atoms4.S3N0.RA0053
public import Solution.Catalog.Atoms4.S3N0.RA0054
public import Solution.Catalog.Atoms4.S3N0.RA0055
public import Solution.Catalog.Atoms4.S3N0.RA0056
public import Solution.Catalog.Atoms4.S3N0.RA0057
public import Solution.Catalog.Atoms4.S3N0.RA0058
public import Solution.Catalog.Atoms4.S3N0.RA0059
public import Solution.Catalog.Atoms4.S3N0.RA0060
public import Solution.Catalog.Atoms4.S3N0.RA0061
public import Solution.Catalog.Atoms4.S3N0.RA0062
public import Solution.Catalog.Atoms4.S3N0.RA0063
public import Solution.Catalog.Atoms4.S3N0.RA0064
public import Solution.Catalog.Atoms4.S3N0.RA0065

/-!
# The catalog lists every algebra of type ⟨1, 3, 0⟩ exactly once

The listing has no repetition because each of its algebras is the least labelling of its
isomorphism class, for the number formed by the cycles of the columns of its table, and these
numbers increase along the listing. It is complete because it has as many entries as there are
isomorphism classes.
-/

public section

namespace RACatalog.S3N0

open Cslib Cslib.RelationAlgebra IntegralAtom

theorem cls_bijective : Function.Bijective cls :=
  IsoClass.bijective_of_least _
    [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
    [0x7888834484128421, 0x7888834484328421, 0x7888874484128421, 0x7888874484328421,
     0xf888834484128421, 0xf888834484328421, 0xf888874484128421, 0xf888874484328421,
     0x7888836486528421, 0x7888836486728421, 0x7888876486728421, 0xf888836486528421,
     0xf888836486728421, 0xf888876486728421, 0x78a88124a2d28421, 0x78a88124a2f28421,
     0x78a88524a2d28421, 0x78a88524a2f28421, 0xf8a88124a2f28421, 0xf8a88524a2f28421,
     0x7ca8cb64a6d28421, 0x7ca8cb64a6f28421, 0x7ca8cf64a6f28421, 0xfca8cf64a6f28421,
     0x1248218448128421, 0x124823c44c328421, 0x124827e44e728421, 0x32c823c4cc328421,
     0x926825a46af28421, 0x926823e46ef28421, 0x926827e46ef28421, 0x32e823e4eef28421,
     0x32e827e4eef28421, 0xb2e827e4eef28421, 0x7ac8a7c4cc328421, 0xfac8a7c4cc328421,
     0x7ac8a7e4ce728421, 0xfac8a7e4ce728421, 0x5a68a3c46c928421, 0x5a68a3c46cb28421,
     0x5a68a7c46cb28421, 0xda68a7c46cb28421, 0x5a68a3e46ed28421, 0x5a68a3e46ef28421,
     0x5a68a7e46ed28421, 0x5a68a7e46ef28421, 0xda68a3e46ed28421, 0xda68a3e46ef28421,
     0xda68a7e46ed28421, 0xda68a7e46ef28421, 0x7ae8a5a4ead28421, 0x7ae8a5a4eaf28421,
     0xfae8a5a4eaf28421, 0x7ae8a3e4eed28421, 0x7ae8a3e4eef28421, 0x7ae8a7e4eed28421,
     0x7ae8a7e4eef28421, 0xfae8a3e4eed28421, 0xfae8a3e4eef28421, 0xfae8a7e4eed28421,
     0xfae8a7e4eef28421, 0x7ee8ebe4eed28421, 0x7ee8ebe4eef28421, 0x7ee8efe4eef28421,
     0xfee8efe4eef28421]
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
      refine .cons mask_ra38 ?_
      refine .cons mask_ra39 ?_
      refine .cons mask_ra40 ?_
      refine .cons mask_ra41 ?_
      refine .cons mask_ra42 ?_
      refine .cons mask_ra43 ?_
      refine .cons mask_ra44 ?_
      refine .cons mask_ra45 ?_
      refine .cons mask_ra46 ?_
      refine .cons mask_ra47 ?_
      refine .cons mask_ra48 ?_
      refine .cons mask_ra49 ?_
      refine .cons mask_ra50 ?_
      refine .cons mask_ra51 ?_
      refine .cons mask_ra52 ?_
      refine .cons mask_ra53 ?_
      refine .cons mask_ra54 ?_
      refine .cons mask_ra55 ?_
      refine .cons mask_ra56 ?_
      refine .cons mask_ra57 ?_
      refine .cons mask_ra58 ?_
      refine .cons mask_ra59 ?_
      refine .cons mask_ra60 ?_
      refine .cons mask_ra61 ?_
      refine .cons mask_ra62 ?_
      refine .cons mask_ra63 ?_
      refine .cons mask_ra64 ?_
      refine .cons mask_ra65 ?_
      exact .nil)
    (by decide +kernel) IsoClass.card_ofSymmNsymm_three_zero (by decide)

/-- Every finite integral relation algebra of type ⟨1, 3, 0⟩ is isomorphic to the algebras of
exactly one class of the catalog. -/
theorem existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 3)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 0) :
    ∃! i, ∃ (g : Set (Cycle (Fin 3) (Fin 0))) (h : LawfulAtomStructure (ofCycles g)),
      cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) :=
  IsoClass.existsUnique_of_bijective cls cls_bijective hA hs hn

end RACatalog.S3N0
