/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part10
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part12
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part13
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part14
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part19
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part20
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part22
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part28
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part34
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part35
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part37
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part39
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part41
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part43

/-!
# The refutation of $1850_{3013}$, part 44
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 44. -/
def lemmas44 : List CycleCode.ChunkLemma :=
  [⟨5, 0o132200010232000320110002310300022130, 0, 1, 4, 1, [0o00200103524, 0o10300105324,
    0o20000302415, 0o30200120534, 0o40200102534, 0o50000402315, 0o60200020543, 0o70500502314,
    0o100500501243, 0o110500503241], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
   ⟨5, 0o213100020213000120330003130200013320, 0, 1, 2, 4, [0o120200241530, 0o131000021435,
    0o140400251430, 0o150200021504, 0o131000041235, 0o160100204153, 0o170100204153,
    0o200400251430, 0o210300325104], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨5, 0o222100020433000240330002330100013310, 0, 1, 2, 4, [0o220000041235, 0o231300325140,
    0o220000041325, 0o231300235140, 0o241200032514, 0o251100103254], [0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o321100030133000210320001330200013220, 0, 1, 4, 2, [0o130300045130, 0o261500541203,
    0o270100010453, 0o300300035142, 0o310500502431, 0o321400054213, 0o330500521430,
    0o340100321054, 0o350100321054, 0o360300105432], [0, 1, 2, 3, 4, 5, 0, 6, 2, 7, 8, 9]⟩]

/-- The networks of the lemmas of part 44 are well formed and occur in no representation. -/
theorem dead44 : ∀ p ∈ lemmas44.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code)),
       lemmas37.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code))])
    (refs :=
      [(16, 0), (10, 5), (15, 0), (15, 1), (5, 33), (16, 1), (6, 1), (1, 120), (7, 24), (15, 2),
       (11, 6), (8, 0), (3, 105), (12, 0), (15, 7), (16, 6), (2, 103), (15, 8), (16, 9), (11, 1),
       (4, 0), (0, 40), (2, 108), (9, 0), (13, 0), (2, 55), (1, 88), (2, 90), (15, 20), (16, 17),
       (14, 25)])
    (imports :=
      [(6, 0o331120030241200320121001410210011220300221130),
       (6, 0o313120030421200140122003210210011220300222130),
       (6, 0o221320020123400210312001230210033120100242110),
       (6, 0o131320010122300310422001240220032220100232210),
       (6, 0o311320030142200110223001420420032240100223210),
       (6, 0o231210020123400310213001220310023130100143110),
       (5, 0o133200010422000340210003220100022110),
       (6, 0o432110040123200310213002220310013130200123120),
       (6, 0o413220040312200130123003110320022230100223210),
       (6, 0o423410040212300220213003120310042130200133120),
       (6, 0o131230010312100330412001140220022120300312230),
       (5, 0o213100020214000120320003130300014230),
       (6, 0o131230010413200340312001130210023120300322130),
       (5, 0o313100030423000140230003220100013310),
       (6, 0o313320030122300110332003230410032340200232120),
       (6, 0o313320030122300110342003230410032440200232120),
       (6, 0o331230030413200340312001130210023120300322130),
       (6, 0o231320020333100330423001340230033220100213310),
       (6, 0o113320010222100120334003230410032340300214130),
       (6, 0o422320040123200210433002240310033330100223110),
       (5, 0o422300040223000220410002240300033130),
       (6, 0o122430010223100220423002240230043220300313330),
       (6, 0o231410020131200310232001320310041330200122120),
       (5, 0o212300020143000110430002440100033310), (5, 0o333100030221000320130003210200011320),
       (6, 0o413320040213200120213003120310033130300223130),
       (6, 0o413320040413200140312003130210033120200222120),
       (6, 0o223140020321200230132003210310011330300422130),
       (6, 0o133330010322200330221003220410032240200321120),
       (6, 0o133330010322200330221003220410032240300321130),
       (6, 0o221330020413200240432001140320033330100322210)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead37 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
