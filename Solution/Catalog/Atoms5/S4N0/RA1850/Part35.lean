/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part9
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part12
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part14
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part18
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part20
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part22
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part24
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part27
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part28
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part30
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part31
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part33
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part34

/-!
# The refutation of $1850_{3013}$, part 35
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 35. -/
def lemmas35 : List CycleCode.ChunkLemma :=
  [⟨5, 0o313100030423000140230003220100013310, 0, 1, 2, 4, [0o00200031504, 0o11300205134,
    0o21100043250, 0o31400053204, 0o40100321450, 0o50400051234], [0, 1, 2, 3, 4, 0, 5]⟩,
   ⟨5, 0o113200010331000130430003340100021310, 0, 1, 2, 2, [0o61100021053, 0o71000004315,
    0o101100002351, 0o110000004315, 0o120000032415, 0o130100302451, 0o141100002153,
    0o151000040325, 0o160000401235, 0o170100402153, 0o200400251403, 0o70300035402, 0o210100402153,
    0o220100402153], [0, 0, 1, 2, 2, 2, 3, 4, 5, 6, 6, 7, 8, 9, 10, 11, 12, 13]⟩]

/-- The networks of the lemmas of part 35 are well formed and occur in no representation. -/
theorem dead35 : ∀ p ∈ lemmas35.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (2, 14), (5, 0), (5, 1), (15, 2), (4, 0), (13, 0), (8, 1), (7, 0), (14, 0),
       (12, 10), (11, 10), (10, 0), (6, 0), (2, 32), (0, 86), (9, 15), (1, 92), (15, 10)])
    (imports :=
      [(5, 0o223300020413000240210003120100033110),
       (6, 0o213410020312100130432003140320042330200112220),
       (5, 0o211100020412000140320001130300012230), (5, 0o133200010422000340210003220100022110),
       (6, 0o423130040212300220341003130410012440200331120),
       (5, 0o422300040223000220410002240300033130), (5, 0o421200040132000210310001330100022110),
       (5, 0o311300030122000110210001220300032130), (5, 0o213100020214000120320003130300014230),
       (5, 0o211200020131000110330001330200021320),
       (6, 0o132120010313300330141002110320013430200231220),
       (6, 0o131330010322100330114001210330032130200314320),
       (5, 0o213100020432000140320003330100012210), (5, 0o311200030123000110210001220300023130),
       (6, 0o231110020131200310432001340320011330200122220),
       (6, 0o213210020312100130423003140230022220200113320),
       (6, 0o241330020232200420313001330210032120100323110),
       (6, 0o213210020312100130423003140230022220300113330),
       (6, 0o213310020312100130423003140230032220300113330)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
