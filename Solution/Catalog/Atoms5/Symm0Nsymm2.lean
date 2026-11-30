/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2
public import Solution.Counts.Atoms5.Symm0Nsymm2
public import Solution.Catalog.Atoms5.S0N2.RA0001
public import Solution.Catalog.Atoms5.S0N2.RA0002
public import Solution.Catalog.Atoms5.S0N2.RA0003
public import Solution.Catalog.Atoms5.S0N2.RA0004
public import Solution.Catalog.Atoms5.S0N2.RA0005
public import Solution.Catalog.Atoms5.S0N2.RA0006
public import Solution.Catalog.Atoms5.S0N2.RA0007
public import Solution.Catalog.Atoms5.S0N2.RA0008
public import Solution.Catalog.Atoms5.S0N2.RA0009
public import Solution.Catalog.Atoms5.S0N2.RA0010
public import Solution.Catalog.Atoms5.S0N2.RA0011
public import Solution.Catalog.Atoms5.S0N2.RA0012
public import Solution.Catalog.Atoms5.S0N2.RA0013
public import Solution.Catalog.Atoms5.S0N2.RA0014
public import Solution.Catalog.Atoms5.S0N2.RA0015
public import Solution.Catalog.Atoms5.S0N2.RA0016
public import Solution.Catalog.Atoms5.S0N2.RA0017
public import Solution.Catalog.Atoms5.S0N2.RA0018
public import Solution.Catalog.Atoms5.S0N2.RA0019
public import Solution.Catalog.Atoms5.S0N2.RA0020
public import Solution.Catalog.Atoms5.S0N2.RA0021
public import Solution.Catalog.Atoms5.S0N2.RA0022
public import Solution.Catalog.Atoms5.S0N2.RA0023
public import Solution.Catalog.Atoms5.S0N2.RA0024
public import Solution.Catalog.Atoms5.S0N2.RA0025
public import Solution.Catalog.Atoms5.S0N2.RA0026
public import Solution.Catalog.Atoms5.S0N2.RA0027
public import Solution.Catalog.Atoms5.S0N2.RA0028
public import Solution.Catalog.Atoms5.S0N2.RA0029
public import Solution.Catalog.Atoms5.S0N2.RA0030
public import Solution.Catalog.Atoms5.S0N2.RA0031
public import Solution.Catalog.Atoms5.S0N2.RA0032
public import Solution.Catalog.Atoms5.S0N2.RA0033
public import Solution.Catalog.Atoms5.S0N2.RA0034
public import Solution.Catalog.Atoms5.S0N2.RA0035
public import Solution.Catalog.Atoms5.S0N2.RA0036
public import Solution.Catalog.Atoms5.S0N2.RA0037
public import Solution.Catalog.Atoms5.S0N2.RA0038
public import Solution.Catalog.Atoms5.S0N2.RA0039
public import Solution.Catalog.Atoms5.S0N2.RA0040
public import Solution.Catalog.Atoms5.S0N2.RA0041
public import Solution.Catalog.Atoms5.S0N2.RA0042
public import Solution.Catalog.Atoms5.S0N2.RA0043
public import Solution.Catalog.Atoms5.S0N2.RA0044
public import Solution.Catalog.Atoms5.S0N2.RA0045
public import Solution.Catalog.Atoms5.S0N2.RA0046
public import Solution.Catalog.Atoms5.S0N2.RA0047
public import Solution.Catalog.Atoms5.S0N2.RA0048
public import Solution.Catalog.Atoms5.S0N2.RA0049
public import Solution.Catalog.Atoms5.S0N2.RA0050
public import Solution.Catalog.Atoms5.S0N2.RA0051
public import Solution.Catalog.Atoms5.S0N2.RA0052
public import Solution.Catalog.Atoms5.S0N2.RA0053
public import Solution.Catalog.Atoms5.S0N2.RA0054
public import Solution.Catalog.Atoms5.S0N2.RA0055
public import Solution.Catalog.Atoms5.S0N2.RA0056
public import Solution.Catalog.Atoms5.S0N2.RA0057
public import Solution.Catalog.Atoms5.S0N2.RA0058
public import Solution.Catalog.Atoms5.S0N2.RA0059
public import Solution.Catalog.Atoms5.S0N2.RA0060
public import Solution.Catalog.Atoms5.S0N2.RA0061
public import Solution.Catalog.Atoms5.S0N2.RA0062
public import Solution.Catalog.Atoms5.S0N2.RA0063
public import Solution.Catalog.Atoms5.S0N2.RA0064
public import Solution.Catalog.Atoms5.S0N2.RA0065
public import Solution.Catalog.Atoms5.S0N2.RA0066
public import Solution.Catalog.Atoms5.S0N2.RA0067
public import Solution.Catalog.Atoms5.S0N2.RA0068
public import Solution.Catalog.Atoms5.S0N2.RA0069
public import Solution.Catalog.Atoms5.S0N2.RA0070
public import Solution.Catalog.Atoms5.S0N2.RA0071
public import Solution.Catalog.Atoms5.S0N2.RA0072
public import Solution.Catalog.Atoms5.S0N2.RA0073
public import Solution.Catalog.Atoms5.S0N2.RA0074
public import Solution.Catalog.Atoms5.S0N2.RA0075
public import Solution.Catalog.Atoms5.S0N2.RA0076
public import Solution.Catalog.Atoms5.S0N2.RA0077
public import Solution.Catalog.Atoms5.S0N2.RA0078
public import Solution.Catalog.Atoms5.S0N2.RA0079
public import Solution.Catalog.Atoms5.S0N2.RA0080
public import Solution.Catalog.Atoms5.S0N2.RA0081
public import Solution.Catalog.Atoms5.S0N2.RA0082
public import Solution.Catalog.Atoms5.S0N2.RA0083

/-!
# The catalog lists every algebra of type ⟨1, 0, 2⟩ exactly once

The listing has no repetition because each of its algebras is the least labelling of its
isomorphism class, for the number formed by the cycles of the columns of its table, and these
numbers increase along the listing. It is complete because it has as many entries as there are
isomorphism classes.
-/

public section

namespace RACatalog.S0N2

open Cslib Cslib.RelationAlgebra IntegralAtom

theorem cls_bijective : Function.Bijective cls :=
  IsoClass.bijective_of_least _
    [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
    [0x40891008a0440a08091040c05041041, 0x10c9050ca08241084f9042f885041041,
     0x10c9050ca08241082c9042c905041041, 0x10c9050ca08241086f9042f985041041,
     0x8090500c08241084f9042f885041041, 0x18c9050ce08241084f9042f885041041,
     0x8090500c08241082c9042c905041041, 0x8090500c08241086f9042f985041041,
     0x18c9050ce08241082c9042c905041041, 0x18c9050ce08241086f9042f985041041,
     0x10c90d0ca0c2410d0c90c2ca05041041, 0x10c90d0ca0c2410d4f90c2fa85041041,
     0x10c90d0ca0c2410d6f90c2fb85041041, 0x10c98d0ca0c6418d8c90c6ce05041041,
     0x10c98d0ca0c6418dcf90c6fe85041041, 0x10c98d0ca0c6418def90c6ff85041041,
     0x18c98d0ce0c6418d8c90c6ce05041041, 0x18c98d0ce0c6418dcf90c6fe85041041,
     0x18c98d0ce0c6418def90c6ff85041041, 0x14c9950caa8641a8ac9146cd05041041,
     0x16cb9d0cbad643ad8c91d6ce05041041, 0x16cb9d0cbad643adcf91d6fe85041041,
     0x16cb9d0cbad643adac91d6cf05041041, 0x16cb9d0cbad643adef91d6ff85041041,
     0x1ecb9d0cfad643ad8c91d6ce05041041, 0x1ecb9d0cfad643adcf91d6fe85041041,
     0x1ecb9d0cfad643adac91d6cf05041041, 0x1ecb9d0cfad643adef91d6ff85041041,
     0x10cd250fa08241184f904af885041041, 0x10cd250fa08241186f904af985041041,
     0x10cd2d0fa0c2411d4f90cafa85041041, 0x10cd2d0fa0c2411d6f90cafb85041041,
     0x10cdad0fa0c6419dcf90cefe85041041, 0x10cdad0fa0c6419def90ceff85041041,
     0x16cfbd0fbad643bd8c91dece05041041, 0x16cfbd0fbad643bdcf91defe85041041,
     0x16cfbd0fbad643bdac91decf05041041, 0x16cfbd0fbad643bdef91deff85041041,
     0x1ecfbd0ffad643bd8c91dece05041041, 0x1ecfbd0ffad643bdcf91defe85041041,
     0x1ecfbd0ffad643bdac91decf05041041, 0x1ecfbd0ffad643bdef91deff85041041,
     0x10fd250fa18a45184f924af885041041, 0x10fd250fa18a45186f924af985041041,
     0x18fd250fe18a45186f924af985041041, 0x10fd2d0fa1ca451d4f92cafa85041041,
     0x10fd2d0fa1ca451d2c92cacb05041041, 0x10fd2d0fa1ca451d6f92cafb85041041,
     0x10fdad0fa1ce459d8c92cece05041041, 0x10fdad0fa1ce459dcf92cefe85041041,
     0x10fdad0fa1ce459dac92cecf05041041, 0x10fdad0fa1ce459def92ceff85041041,
     0x18fdad0fe1ce459d8c92cece05041041, 0x18fdad0fe1ce459dcf92cefe85041041,
     0x18fdad0fe1ce459dac92cecf05041041, 0x18fdad0fe1ce459def92ceff85041041,
     0x43d3d038bca453d4f93cafa85041041, 0x14fd3d0fabca453d4f93cafa85041041,
     0x14fdb50fab8e45b8cf934efc85041041, 0x14fdb50fab8e45b8ef934efd85041041,
     0xc3db503cb8e45b8ac934ecd05041041, 0xc3db503cb8e45b8ef934efd85041041,
     0x1cfdb50feb8e45b8ef934efd85041041, 0x14fdbd0fabce45bd8c93cece05041041,
     0x14fdbd0fabce45bdcf93cefe85041041, 0x43dbd038bce45bdef93ceff85041041,
     0x14fdbd0fabce45bdac93cecf05041041, 0x14fdbd0fabce45bdef93ceff85041041,
     0xc3dbd03cbce45bdcf93cefe85041041, 0x1cfdbd0febce45bd8c93cece05041041,
     0x1cfdbd0febce45bdcf93cefe85041041, 0xc3dbd03cbce45bdac93cecf05041041,
     0xc3dbd03cbce45bdef93ceff85041041, 0x1cfdbd0febce45bdac93cecf05041041,
     0x1cfdbd0febce45bdef93ceff85041041, 0x63fbd039bde47bdcf93defe85041041,
     0x16ffbd0fbbde47bdcf93defe85041041, 0x63fbd039bde47bdef93deff85041041,
     0x16ffbd0fbbde47bdac93decf05041041, 0x16ffbd0fbbde47bdef93deff85041041,
     0xe3fbd03dbde47bdac93decf05041041, 0xe3fbd03dbde47bdef93deff85041041,
     0x1effbd0ffbde47bdef93deff85041041]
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
      refine .cons mask_ra66 ?_
      refine .cons mask_ra67 ?_
      refine .cons mask_ra68 ?_
      refine .cons mask_ra69 ?_
      refine .cons mask_ra70 ?_
      refine .cons mask_ra71 ?_
      refine .cons mask_ra72 ?_
      refine .cons mask_ra73 ?_
      refine .cons mask_ra74 ?_
      refine .cons mask_ra75 ?_
      refine .cons mask_ra76 ?_
      refine .cons mask_ra77 ?_
      refine .cons mask_ra78 ?_
      refine .cons mask_ra79 ?_
      refine .cons mask_ra80 ?_
      refine .cons mask_ra81 ?_
      refine .cons mask_ra82 ?_
      refine .cons mask_ra83 ?_
      exact .nil)
    (by decide +kernel) IsoClass.card_ofSymmNsymm_zero_two (by decide)

/-- Every finite integral relation algebra of type ⟨1, 0, 2⟩ is isomorphic to the algebras of
exactly one class of the catalog. -/
theorem existsUnique_cls {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = 0)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * 2) :
    ∃! i, ∃ (g : Set (Cycle (Fin 0) (Fin 2))) (h : LawfulAtomStructure (ofCycles g)),
      cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) :=
  IsoClass.existsUnique_of_bijective cls cls_bijective hA hs hn

end RACatalog.S0N2
