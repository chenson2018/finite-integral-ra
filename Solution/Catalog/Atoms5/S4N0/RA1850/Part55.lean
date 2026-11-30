/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part18
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part22
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part23
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part31
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part46
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part48
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part49
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part51
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part52
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part53
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part54

/-!
# The refutation of $1850_{3013}$, part 55
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 55. -/
def lemmas55 : List CycleCode.ChunkLemma :=
  [⟨5, 0o144200010421000440140004210200021420, 0, 1, 1, 1, [0o00000032415, 0o10100143250,
    0o20100132450, 0o30500502143, 0o40100014350, 0o51500502413], [0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o214100020224000120420004240400014240, 0, 1, 3, 3, [0o60500521304, 0o40100030452,
    0o70400050213, 0o70400051302, 0o100000401235, 0o110400053024], [0, 1, 2, 2, 3, 3, 3, 4, 5]⟩,
   ⟨5, 0o123200010431000240340003330100021410, 0, 1, 3, 2, [0o121200040513, 0o130500530421,
    0o140100413250, 0o151100004351, 0o160100003154, 0o170000040325, 0o200100002054,
    0o211000004315, 0o220400054013, 0o230100402351], [0, 1, 2, 3, 4, 5, 6, 7, 8, 3, 4, 9]⟩,
   ⟨5, 0o412200040412000140310002130300022130, 0, 1, 4, 4, [0o240400054312, 0o200300005124,
    0o250500530214, 0o260300025314], [0, 1, 2, 3]⟩,
   ⟨5, 0o212300020143000110430002440300033330, 0, 1, 1, 2, [0o270000043215, 0o300300435210,
    0o310000403215, 0o200000003105, 0o200000002105, 0o170100043250, 0o320300015234], [0, 1, 2, 3,
    3, 3, 4, 4, 4, 4, 3, 3, 3, 3, 4, 4, 4, 3, 3, 3, 5, 6]⟩]

/-- The networks of the lemmas of part 55 are well formed and occur in no representation. -/
theorem dead55 : ∀ p ∈ lemmas55.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas46.map (fun l => (l.n, l.code)),
       lemmas48.map (fun l => (l.n, l.code)),
       lemmas49.map (fun l => (l.n, l.code)),
       lemmas51.map (fun l => (l.n, l.code)),
       lemmas52.map (fun l => (l.n, l.code)),
       lemmas53.map (fun l => (l.n, l.code)),
       lemmas54.map (fun l => (l.n, l.code))])
    (refs :=
      [(12, 0), (8, 6), (12, 2), (12, 1), (5, 0), (0, 10), (12, 3), (1, 0), (12, 4), (10, 4),
       (7, 0), (12, 5), (12, 6), (6, 2), (10, 6), (3, 0), (11, 0), (2, 0), (6, 4), (12, 7),
       (12, 8), (9, 22), (8, 3), (12, 9), (12, 10), (12, 11), (4, 26)])
    (imports :=
      [(6, 0o142210010412100440412002140420022140100112210),
       (6, 0o421120040142200210421001440240012220100221410),
       (6, 0o214120020412100140424004140420012240100214210),
       (6, 0o131310010422100340144001210420032440100114210),
       (5, 0o421200040132000210310001330100022110),
       (6, 0o124120010433100240414004340410013140300214130),
       (6, 0o131310010422100340244001220420032440100114210),
       (5, 0o313300030244000120420003440200034220),
       (6, 0o141210010424300440423001240230024220300133330),
       (5, 0o333300030422000340210003220100032110), (5, 0o312100030211000120330002130200011320),
       (6, 0o232120020114300310241002120230014420300231330),
       (6, 0o312320030332100130421002340140032210300211430),
       (5, 0o312100030112000110220002120300012230), (5, 0o113200010331000130230003320200021320),
       (5, 0o212300020143000110430002440100033310), (4, 0o432000040320000330100002210),
       (5, 0o311200030123000110210001220300023130), (5, 0o332100030231000320110002310300011130),
       (6, 0o221330020413100240433001140330033330200313320),
       (6, 0o422310040144300210421002440140034210300131430),
       (6, 0o244420020241400420132004410310041330200242120),
       (6, 0o142320010443100440244002420140033410200214420),
       (6, 0o333310030212100320141003110410032440200111120),
       (6, 0o221230020114300210121001110430024240300331330),
       (6, 0o321230030333100230141001310410023440200311120),
       (6, 0o313330030244200120444003440110034410200324120)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead46 <|
      CycleCode.dead_cons dead48 <|
      CycleCode.dead_cons dead49 <|
      CycleCode.dead_cons dead51 <|
      CycleCode.dead_cons dead52 <|
      CycleCode.dead_cons dead53 <|
      CycleCode.dead_cons dead54 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
