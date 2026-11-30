/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part9
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part12
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part13
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part14
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part15
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part16
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part20
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part21
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part22
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part23
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part24
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part27
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part31
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part32
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part34
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part35
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part36
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part38
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part40
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part41
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part44
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part46
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part47
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part48
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part49

/-!
# The refutation of $1850_{3013}$, part 50
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 50. -/
def lemmas50 : List CycleCode.ChunkLemma :=
  [⟨5, 0o211100020432000140320001330100012210, 0, 1, 1, 2, [0o01400053210, 0o10200421530,
    0o20300425130, 0o30300425130, 0o01400052310, 0o40000003215, 0o50400052134, 0o60100023154,
    0o71100034251, 0o100100032450, 0o110100043251, 0o01100043250, 0o120100043250], [0, 0, 0, 1, 2,
    3, 4, 4, 4, 5, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
   ⟨5, 0o133300010232000320140003310200032420, 0, 1, 1, 1, [0o130000320415, 0o140000041305,
    0o120400052043, 0o150200040531, 0o160000320145, 0o171300235104, 0o201200103524,
    0o211200043501, 0o221200403521, 0o70200031542, 0o230100002451, 0o241000402315, 0o251000402315,
    0o260000432015, 0o271200023541, 0o301200034521, 0o310000032015], [0, 1, 2, 3, 4, 5, 6, 7, 8,
    9, 10, 11, 1, 12, 3, 13, 14, 15, 16, 16, 16, 16]⟩,
   ⟨5, 0o224100020423000240230004220200013320, 0, 1, 4, 4, [0o320200234501, 0o320200324501], [0,
    1]⟩,
   ⟨5, 0o332200030432000340320002330100022210, 0, 1, 3, 1, [0o141000004125, 0o330000123405,
    0o341200420531, 0o00400053201, 0o141000004135, 0o330000132405, 0o341200430521, 0o350000003245,
    0o360100324150, 0o351100043251, 0o00400052301, 0o41000013205], [0, 1, 2, 0, 3, 3, 4, 5, 6, 7,
    8, 9, 4, 10, 10, 11, 11, 11]⟩,
   ⟨5, 0o311100030133000110320001330200013220, 0, 1, 4, 2, [0o370300045130, 0o400400351204,
    0o411200420513, 0o421300415203, 0o431300345012, 0o440100010453, 0o120300045032,
    0o450300435012, 0o460300105432], [0, 1, 2, 3, 0, 4, 5, 6, 7, 8]⟩,
   ⟨5, 0o313200030241000120210003420300021130, 0, 1, 4, 3, [0o470100023154, 0o500300425310,
    0o511100031452, 0o520300425310, 0o531100023451, 0o41000043125, 0o351400053124,
    0o540100134052], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨5, 0o312100030231000120310002330300011130, 0, 1, 4, 4, [0o351300035142, 0o550300205314,
    0o561300045132], [0, 1, 2]⟩,
   ⟨5, 0o212100020423000140230002220100013310, 0, 1, 2, 1, [0o01400053201, 0o570000014235,
    0o600000401235, 0o610000401235, 0o01400052301, 0o40000013205, 0o620000120345, 0o71100034250,
    0o631100003254, 0o640200430521, 0o650100413250, 0o660100413250, 0o670100413250], [0, 0, 0, 1,
    2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

/-- The networks of the lemmas of part 50 are well formed and occur in no representation. -/
theorem dead50 : ∀ p ∈ lemmas50.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas44.map (fun l => (l.n, l.code)),
       lemmas46.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code)),
       lemmas48.map (fun l => (l.n, l.code)),
       lemmas49.map (fun l => (l.n, l.code))])
    (refs :=
      [(19, 0), (17, 8), (13, 16), (21, 14), (25, 1), (6, 42), (3, 16), (22, 0), (16, 0), (28, 0),
       (15, 0), (28, 1), (9, 0), (12, 1), (28, 2), (3, 61), (3, 20), (24, 0), (14, 9), (25, 3),
       (3, 58), (3, 59), (1, 97), (3, 60), (7, 1), (4, 0), (28, 5), (28, 12), (21, 29), (27, 2),
       (18, 7), (10, 0), (28, 13), (0, 5), (23, 18), (20, 18), (12, 0), (28, 14), (26, 15),
       (24, 2), (28, 20), (5, 0), (28, 19), (2, 0), (28, 21), (28, 22), (11, 7), (28, 32),
       (28, 34), (28, 35), (3, 17), (25, 0), (6, 35), (28, 33), (26, 0), (8, 63)])
    (imports :=
      [(5, 0o313100030423000140230003220100013310),
       (6, 0o111210010314200130231001120310024330200121120),
       (6, 0o121210010134200210231001320310024330200121120),
       (6, 0o131210010134200310231001320310024330200121120),
       (5, 0o221100020432000240320001330200012220),
       (6, 0o121210010222300220341001230310022430200131120),
       (6, 0o221110020433100240312001330210013120100112110),
       (5, 0o341200030131000410220001320300021230), (5, 0o421200040132000210310001330100022110),
       (6, 0o122110010211100220433002140330011330200113320),
       (5, 0o213100020432000140320003330100012210),
       (6, 0o221310020431200240321001330310031230100121110),
       (5, 0o313200030321000130210003220100021110), (5, 0o311300030122000110210001220300032130),
       (6, 0o223120020413200240231003120310013330200221120),
       (6, 0o331420030323100330112001210320043130200212220),
       (6, 0o321120030314200230231001120310014330200221120),
       (5, 0o132200010232000320110002310300022130),
       (6, 0o212220020314300130232002120310024330100232110),
       (5, 0o431200040321000330330001230100021310),
       (6, 0o221210020433100240312001330210023120100112110),
       (6, 0o221220020433100240312001330210023120100212110),
       (6, 0o133320010223200320413003240210033120100223110),
       (6, 0o431230040322100330312001230210022120200312120),
       (5, 0o133200010422000340210003220100022110), (5, 0o223300020413000240210003120100033110),
       (6, 0o421320040243200220214001420440033140200224420),
       (6, 0o332110030432100340322002330220012220300112230),
       (6, 0o232230020314200330231002120310024330200321120),
       (5, 0o222300020432000240320002330100032210),
       (6, 0o433220040332200330222003320110022210300222130),
       (5, 0o213100020214000120320003130300014230),
       (6, 0o131330010214300320321001130210034220100331110),
       (6, 0o113120010312100130432003140320012330200212220),
       (6, 0o121120010323200230142001210310013430200222120),
       (6, 0o212210020211100120433002140330021330200113320),
       (5, 0o212300020143000110430002440100033310),
       (6, 0o331110030333100330422001340220013220300112230),
       (6, 0o221330020413200240432001140310033330100322110),
       (5, 0o222100020433000240330002330100013310),
       (6, 0o123320010222100220334003230410032340300214130),
       (5, 0o422300040223000220410002240300033130),
       (6, 0o113320010222100120434003240410032340300214130),
       (5, 0o313300030244000120420003440200034220),
       (6, 0o433320040313200330241003120410033440300221130),
       (6, 0o132310010413100340344002130330033430200114320),
       (6, 0o142110010432100440444002340220012420300114230),
       (6, 0o113320010222100120121003210410032240300211130),
       (6, 0o121220010133200210221001320410023240300221130),
       (6, 0o121230010133200210221001320410023240300321130),
       (6, 0o212210020341300130312002430210021120100132110),
       (5, 0o223100020413000240210003120200013120),
       (6, 0o214120020314200130231004120310014330200221120),
       (6, 0o221110020221100220433001240330011330200113320),
       (6, 0o221210020221100220433001240330021330200113320),
       (6, 0o221310020221100220433001240330031330200113320)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead44 <|
      CycleCode.dead_cons dead46 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_cons dead48 <|
      CycleCode.dead_cons dead49 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
