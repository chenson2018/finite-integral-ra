/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part18
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part35
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part40
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part50
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part51
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part71
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part115
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part116
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part139
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part141
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part142
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part153
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part161
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part163
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1021
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1050
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1284
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1309
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1451
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1452
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1658
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1678
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1704
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1721
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1736
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1751
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1771
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1772
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1774
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1785
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1797
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1802
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1803
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1804
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1804. -/
def lemmas1804 : List CycleCode.ChunkLemma :=
  [⟨8, 0o311331430314213130242321120413434440231322120231133320343241330, 0, 1, 4, 4,
    [0x01110326487, 0x10431680547, 0x21303468517, 0x30447681530, 0x40520836471, 0x51364308271,
    0x61535871046, 0x70515837604, 0x80145760183], [0, 1, 2, 3, 4, 5, 6, 7, 8, 1, 3, 6]⟩,
   ⟨8, 0o342131330331414430231442320134111310333341330421144340134413210, 0, 1, 3, 4,
    [0x91261537802, 0xa1113672485, 0xb0785427361, 0xc1037561428, 0xd0783267541, 0xe0236517802,
    0xf0465781320, 0x100781756320, 0x111463781502, 0x121215736820, 0x130415387602, 0x141363718520,
    0x150786317502, 0x161363718502, 0x171668531720, 0x181027614358, 0x191500817652,
    0x1a1331578620, 0x1b1678324516, 0x1c0550827316], [0, 1, 2, 3, 0, 4, 0, 5, 6, 7, 8, 9, 10, 11,
    12, 13, 14, 15, 16, 17, 18, 19, 8, 9, 10, 11, 12, 13, 16, 17]⟩,
   ⟨8, 0o331424430131333310433141340344241330113233410214314120143423110, 0, 1, 3, 4,
    [0x121217365840, 0xf0457381640, 0x150785613704, 0x1d1215342876, 0x1e1406183574,
    0x1f1063215748, 0x130417683504, 0x1a1361738540, 0x100781375640, 0x161356318704,
    0x200301638547, 0x210506853147, 0x220152314687, 0x1c0570843615, 0x111456381704,
    0x141356318740, 0x231787312465, 0x241064321578, 0x251141362587], [0, 1, 2, 3, 4, 5, 6, 7, 8,
    9, 10, 11, 12, 13, 14, 15, 16, 0, 1, 2, 6, 8, 17, 10, 18]⟩]

/-- The networks of the lemmas of part 1804 are well formed and occur in no representation. -/
theorem dead1804 : ∀ p ∈ lemmas1804.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas18.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code)),
       lemmas50.map (fun l => (l.n, l.code)),
       lemmas51.map (fun l => (l.n, l.code)),
       lemmas71.map (fun l => (l.n, l.code)),
       lemmas115.map (fun l => (l.n, l.code)),
       lemmas116.map (fun l => (l.n, l.code)),
       lemmas139.map (fun l => (l.n, l.code)),
       lemmas141.map (fun l => (l.n, l.code)),
       lemmas142.map (fun l => (l.n, l.code)),
       lemmas153.map (fun l => (l.n, l.code)),
       lemmas161.map (fun l => (l.n, l.code)),
       lemmas163.map (fun l => (l.n, l.code)),
       lemmas1021.map (fun l => (l.n, l.code)),
       lemmas1050.map (fun l => (l.n, l.code)),
       lemmas1284.map (fun l => (l.n, l.code)),
       lemmas1309.map (fun l => (l.n, l.code)),
       lemmas1451.map (fun l => (l.n, l.code)),
       lemmas1452.map (fun l => (l.n, l.code)),
       lemmas1658.map (fun l => (l.n, l.code)),
       lemmas1678.map (fun l => (l.n, l.code)),
       lemmas1704.map (fun l => (l.n, l.code)),
       lemmas1721.map (fun l => (l.n, l.code)),
       lemmas1736.map (fun l => (l.n, l.code)),
       lemmas1751.map (fun l => (l.n, l.code)),
       lemmas1771.map (fun l => (l.n, l.code)),
       lemmas1772.map (fun l => (l.n, l.code)),
       lemmas1774.map (fun l => (l.n, l.code)),
       lemmas1785.map (fun l => (l.n, l.code)),
       lemmas1797.map (fun l => (l.n, l.code)),
       lemmas1802.map (fun l => (l.n, l.code)),
       lemmas1803.map (fun l => (l.n, l.code))])
    (refs :=
      [(19, 14), (30, 1), (21, 6), (31, 1), (16, 9), (28, 22), (22, 7), (32, 2), (29, 10), (4, 6),
       (26, 23), (15, 18), (7, 17), (24, 7), (17, 20), (12, 13), (9, 17), (4, 7), (3, 6), (1, 29),
       (8, 15), (1, 31), (2, 13), (0, 9), (5, 8), (25, 3), (20, 1), (14, 23), (32, 3), (27, 4),
       (28, 31), (11, 13), (13, 4), (6, 9), (13, 6), (23, 20), (18, 16), (10, 31)])
    (imports :=
      [(8, 0o442143140144333410233142420211414320114433110413311140213444120),
       (8, 0o341144330143331410133131410413313340244433120214313420131334110),
       (8, 0o134324310331344330142414310441431440132232410414441340134142110),
       (8, 0o113324410331134130413433340411431140333213130424341340144343210),
       (8, 0o312213230413443140313242130443323140131143410133423310123431310),
       (8, 0o134424110334114330142444310343444430123212410424143240114443210),
       (8, 0o334413330114224310433414140131444310441123340343241430134141410),
       (8, 0o343113330141322410134413410341411330341134430313241430432141140),
       (8, 0o211431420132344110341331330314442430341331130431434440144341310),
       (8, 0o141413310341313430434311440134441310144134310413134440233144120),
       (8, 0o411333340114134110434141140423334340411314240123313110434431240),
       (8, 0o311144430214334120321341130334414230131431310134334310144441310),
       (8, 0o141414310341243430432141440143341310333122430414413340133433110),
       (8, 0o411432440311313130431341140333141330421331340242133220443411440),
       (8, 0o133143310313444330443413140141413410133443410313441330234143120),
       (8, 0o333114430414314340211333120413314140341131130334133430244331320),
       (8, 0o441313340141341410431331440331431330144131310333431430231344320),
       (8, 0o141143310134444410113441310314414130313443130313444130234443120),
       (8, 0o314133130344113130142444410134414410133312310443144340213443420),
       (8, 0o434111440314341330411334140413314140333131130441433340241333420),
       (8, 0o141443310143444410113441410333143130144443310133443410234414320),
       (8, 0o344213330113344410313334130141423110433133440413431340234343120),
       (8, 0o141443310143444410133441410331343330144443310313441430234434120),
       (8, 0o341143330133144410433131340414413340131413110443414340234341420),
       (8, 0o433441440412133340141433110343342430121411410431343240143331310),
       (6, 0o311440030113300110434001140430043340100434310),
       (8, 0o441314440313131430344131130344433430144114410334314430241344320),
       (8, 0o114231410341433130414414440413321140234344120341343330143134410),
       (8, 0o431434340323314330344441230334443430113334310314144130134443110),
       (8, 0o113233410434141140413313340311424130124313110433431240441144340),
       (8, 0o414433240411144140311334130334141130434311340433434340124314310),
       (8, 0o144144310114343410242314120133314410433432340144433310133133410),
       (8, 0o133342410314144330111333110433434140431411340432433340144341310),
       (8, 0o334312430111333310444334140314331430134134110442334340143334410),
       (8, 0o331414330124312310131441210434444340331131330434144340132441310),
       (8, 0o113343310332144130114143310234132120344414330433414440134414310),
       (8, 0o414414340433314140114334310242343120133134410444132340134333410),
       (8, 0o344334130142133410114334410413432140432314140344333330113342410)])
    (CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead50 <|
      CycleCode.dead_cons dead51 <|
      CycleCode.dead_cons dead71 <|
      CycleCode.dead_cons dead115 <|
      CycleCode.dead_cons dead116 <|
      CycleCode.dead_cons dead139 <|
      CycleCode.dead_cons dead141 <|
      CycleCode.dead_cons dead142 <|
      CycleCode.dead_cons dead153 <|
      CycleCode.dead_cons dead161 <|
      CycleCode.dead_cons dead163 <|
      CycleCode.dead_cons dead1021 <|
      CycleCode.dead_cons dead1050 <|
      CycleCode.dead_cons dead1284 <|
      CycleCode.dead_cons dead1309 <|
      CycleCode.dead_cons dead1451 <|
      CycleCode.dead_cons dead1452 <|
      CycleCode.dead_cons dead1658 <|
      CycleCode.dead_cons dead1678 <|
      CycleCode.dead_cons dead1704 <|
      CycleCode.dead_cons dead1721 <|
      CycleCode.dead_cons dead1736 <|
      CycleCode.dead_cons dead1751 <|
      CycleCode.dead_cons dead1771 <|
      CycleCode.dead_cons dead1772 <|
      CycleCode.dead_cons dead1774 <|
      CycleCode.dead_cons dead1785 <|
      CycleCode.dead_cons dead1797 <|
      CycleCode.dead_cons dead1802 <|
      CycleCode.dead_cons dead1803 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
