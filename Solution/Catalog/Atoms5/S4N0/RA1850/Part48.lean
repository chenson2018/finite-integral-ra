/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part13
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part14
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part15
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part16
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part25
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part27
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part28
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part31
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part35
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part38
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part40
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part42
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part44
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part45
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part46
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part47

/-!
# The refutation of $1850_{3013}$, part 48
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 48. -/
def lemmas48 : List CycleCode.ChunkLemma :=
  [⟨5, 0o312100030211000120330002130200011320, 0, 1, 2, 4, [0o00300025103, 0o10300015430,
    0o20500512340, 0o30200430512, 0o41300035024, 0o51300025104, 0o60100204153], [0, 0, 1, 2, 3, 4,
    5, 1, 5, 6]⟩,
   ⟨5, 0o123200010331000230130003310200021320, 0, 1, 2, 4, [0o70200013520, 0o01200021543,
    0o101200041503, 0o50300005143, 0o110000304125, 0o120000410325, 0o130300025043,
    0o140100403152], [0, 1, 2, 3, 4, 5, 6, 2, 3, 7]⟩,
   ⟨5, 0o222300020432000240320002330100032210, 0, 1, 1, 2, [0o151400053210, 0o161000024015,
    0o170000410235, 0o201200421530, 0o151400052310, 0o210000003215, 0o161000034015,
    0o170000410325, 0o201200431520, 0o220400153240, 0o230500513240, 0o240100432051], [0, 0, 0, 0,
    1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 7, 8, 9, 10, 11]⟩]

/-- The networks of the lemmas of part 48 are well formed and occur in no representation. -/
theorem dead48 : ∀ p ∈ lemmas48.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas13.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code)),
       lemmas42.map (fun l => (l.n, l.code)),
       lemmas44.map (fun l => (l.n, l.code)),
       lemmas45.map (fun l => (l.n, l.code)),
       lemmas46.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (7, 0), (0, 76), (13, 5), (3, 0), (12, 2), (15, 1), (10, 0), (5, 0), (4, 11),
       (6, 15), (11, 0), (15, 4), (8, 0), (14, 4), (15, 7), (2, 11), (14, 1), (0, 30), (13, 17),
       (9, 27)])
    (imports :=
      [(5, 0o133200010422000340210003220100022110), (5, 0o421200040132000210310001330100022110),
       (6, 0o413220040312200130213003120310022130100223110),
       (6, 0o311210030141200110223001420410021240300123130),
       (5, 0o313200030321000130210003220100021110), (5, 0o222100020433000240330002330100013310),
       (6, 0o313320030122100110243003220410032440300213130),
       (5, 0o341200030131000410220001320300021230), (5, 0o213100020432000140320003330100012210),
       (6, 0o113330010223200120324003230140033210200324420),
       (6, 0o321210030231400220132001310310021330300142130),
       (5, 0o332300030231000320210002320100031110),
       (6, 0o213320020122300110343003230410032440300233130),
       (5, 0o313100030423000140230003220100013310), (5, 0o332100030231000320110002310300011130),
       (6, 0o232220020133200310221002320410023240300221130),
       (6, 0o332320030214300320321002130210034220300231130),
       (5, 0o221100020432000240320001330200012220),
       (6, 0o233210020331100330422003340220021220300112230),
       (6, 0o233210020332100330422003340220022220300112230),
       (6, 0o223320020423300240233003220110033310200233120)])
    (CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead42 <|
      CycleCode.dead_cons dead44 <|
      CycleCode.dead_cons dead45 <|
      CycleCode.dead_cons dead46 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
