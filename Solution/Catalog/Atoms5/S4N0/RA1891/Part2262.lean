/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part481
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part643
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part655
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part711
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part743
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part923
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1088
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1199
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1212
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1214
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1244
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1303
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1319
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1365
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1371
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1406
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1415
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1440
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1474
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1497
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1511
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1538
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1584
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1599
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1641
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1675
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1698
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1729
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1825
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1853
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1864
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1872
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1886
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1929
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1954
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1963
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1966
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1995
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2000
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2079
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2101
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2130
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2200
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2220
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2240
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2242
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2243
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2247
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2249
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2262
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2262. -/
def lemmas2262 : List CycleCode.ChunkLemma :=
  [⟨8, 0o411433440341433130311121430433341140343341330443313440143233410, 0, 1, 4, 2,
    [0x01618247305, 0x10471283405, 0x20628017463, 0x31563820147, 0x40638260174, 0x51260123847,
    0x61321638074, 0x71787420163, 0x81401283674, 0x91561830247, 0xa0227014836, 0xb0202361874], [0,
    1, 2, 3, 2, 3, 4, 5, 6, 4, 5, 6, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11]⟩,
   ⟨8, 0o341143330344344430341341430311314430331431130443431340134431410, 0, 1, 2, 4,
    [0xc0638605714, 0xd0316528403], [0, 1]⟩,
   ⟨8, 0o144433310414343440314334130114144110334334130443434340133314410, 0, 1, 2, 4,
    [0xe1202763841, 0x40638251067, 0x51251023876, 0x61320538167, 0x71786721053, 0x81410283567,
    0xf0201243867], [0, 1, 2, 3, 4, 1, 5, 2, 6]⟩,
   ⟨8, 0o243134320214343420413133140344114130134333410344414330433314440, 0, 1, 3, 3,
    [0x101564820351, 0x110608624351, 0x120200023840, 0x131524865103, 0x140404187523,
    0x150514857032], [0, 0, 1, 2, 2, 2, 2, 3, 4, 5]⟩,
   ⟨8, 0o413314340344433130134443410234134320344144330314344430133414110, 0, 1, 4, 3,
    [0x161201632857, 0x171272456810, 0x181075106238, 0x120300058710, 0x191100754683,
    0x1a1200756801, 0x1b0561807234, 0x120400083620], [0, 1, 2, 3, 4, 5, 3, 0, 6, 3, 3, 3, 7, 7, 7,
    7, 7, 7, 7, 7, 7, 7, 7, 3]⟩,
   ⟨8, 0o333441430143314310434343440431143340113434310331131130444413340, 0, 1, 2, 1,
    [0x1c0000437618, 0x1d0527843056, 0x1e0303478256], [0, 0, 1, 2, 0, 0]⟩,
   ⟨8, 0o314434130411443140413334140343341130122343410114433210413332140, 0, 1, 4, 3,
    [0x1f1638076142, 0x200065374018, 0x211206713842, 0x220301468275, 0x231400684721,
    0x241515820346, 0x251536814207, 0x261212643870, 0x271402184675, 0x280446582107,
    0x290648170635], [0, 1, 2, 3, 4, 5, 6, 1, 4, 6, 7, 8, 9, 10, 8]⟩,
   ⟨8, 0o314433430331441130434314340334141330443344340113434410341113130, 0, 1, 1, 2,
    [0x1c0000526408, 0x1d0574825136, 0x1e0315248736], [0, 0, 0, 0, 1, 2]⟩,
   ⟨8, 0o341433330143244410134341410113343310344324130413433440134434110, 0, 1, 3, 4,
    [0x2a1783152407, 0x2b1785461703, 0x1a1200567810, 0x230200465810, 0x2c0302318765,
    0x1d1107251683, 0x120200065810, 0x2d0783675410, 0x2e0337648501, 0x2f1787563210,
    0x300310278365, 0x1e1161572083], [0, 1, 2, 3, 4, 5, 6, 7, 6, 8, 6, 9, 6, 8, 1, 2, 3, 10, 11,
    6, 7]⟩,
   ⟨8, 0o111433410233324120333441330213343320433333140143243310144433410, 0, 1, 3, 4,
    [0x1a1200753810, 0x120200057810, 0x311326018357, 0x1a0500820175, 0x1a1500854701,
    0x320780216574, 0x120100010285, 0x121300048710, 0x231200547801, 0x330780321657,
    0x341505826174], [0, 1, 0, 1, 2, 3, 4, 4, 5, 1, 1, 1, 1, 6, 6, 6, 6, 7, 8, 6, 6, 6, 6, 9,
    10]⟩,
   ⟨8, 0o112134210433414140343432330414413440433343140314144330124343110, 0, 1, 4, 3,
    [0x351441380257, 0x360312548037, 0x370012605438, 0x380002135748, 0x391101246583], [0, 0, 0, 1,
    2, 3, 3, 4]⟩]

/-- The networks of the lemmas of part 2262 are well formed and occur in no representation. -/
theorem dead2262 : ∀ p ∈ lemmas2262.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas481.map (fun l => (l.n, l.code)),
       lemmas643.map (fun l => (l.n, l.code)),
       lemmas655.map (fun l => (l.n, l.code)),
       lemmas711.map (fun l => (l.n, l.code)),
       lemmas743.map (fun l => (l.n, l.code)),
       lemmas923.map (fun l => (l.n, l.code)),
       lemmas1088.map (fun l => (l.n, l.code)),
       lemmas1199.map (fun l => (l.n, l.code)),
       lemmas1212.map (fun l => (l.n, l.code)),
       lemmas1214.map (fun l => (l.n, l.code)),
       lemmas1244.map (fun l => (l.n, l.code)),
       lemmas1303.map (fun l => (l.n, l.code)),
       lemmas1319.map (fun l => (l.n, l.code)),
       lemmas1365.map (fun l => (l.n, l.code)),
       lemmas1371.map (fun l => (l.n, l.code)),
       lemmas1406.map (fun l => (l.n, l.code)),
       lemmas1415.map (fun l => (l.n, l.code)),
       lemmas1440.map (fun l => (l.n, l.code)),
       lemmas1474.map (fun l => (l.n, l.code)),
       lemmas1497.map (fun l => (l.n, l.code)),
       lemmas1511.map (fun l => (l.n, l.code)),
       lemmas1538.map (fun l => (l.n, l.code)),
       lemmas1576.map (fun l => (l.n, l.code)),
       lemmas1584.map (fun l => (l.n, l.code)),
       lemmas1599.map (fun l => (l.n, l.code)),
       lemmas1641.map (fun l => (l.n, l.code)),
       lemmas1675.map (fun l => (l.n, l.code)),
       lemmas1698.map (fun l => (l.n, l.code)),
       lemmas1729.map (fun l => (l.n, l.code)),
       lemmas1825.map (fun l => (l.n, l.code)),
       lemmas1853.map (fun l => (l.n, l.code)),
       lemmas1864.map (fun l => (l.n, l.code)),
       lemmas1872.map (fun l => (l.n, l.code)),
       lemmas1886.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1929.map (fun l => (l.n, l.code)),
       lemmas1954.map (fun l => (l.n, l.code)),
       lemmas1963.map (fun l => (l.n, l.code)),
       lemmas1966.map (fun l => (l.n, l.code)),
       lemmas1995.map (fun l => (l.n, l.code)),
       lemmas2000.map (fun l => (l.n, l.code)),
       lemmas2079.map (fun l => (l.n, l.code)),
       lemmas2101.map (fun l => (l.n, l.code)),
       lemmas2130.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2200.map (fun l => (l.n, l.code)),
       lemmas2220.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2240.map (fun l => (l.n, l.code)),
       lemmas2242.map (fun l => (l.n, l.code)),
       lemmas2243.map (fun l => (l.n, l.code)),
       lemmas2247.map (fun l => (l.n, l.code)),
       lemmas2249.map (fun l => (l.n, l.code))])
    (refs :=
      [(20, 11), (20, 12), (25, 9), (7, 9), (21, 30), (24, 28), (23, 21), (1, 30), (52, 17),
       (10, 8), (3, 28), (22, 20), (52, 20), (30, 3), (19, 11), (37, 7), (33, 17), (38, 23),
       (34, 5), (51, 16), (43, 2), (18, 24), (45, 28), (35, 5), (36, 27), (41, 16), (44, 0),
       (50, 29), (11, 15), (52, 26), (40, 16), (0, 19), (5, 9), (0, 18), (28, 18), (47, 22),
       (32, 26), (13, 12), (17, 16), (2, 16), (8, 27), (52, 27), (42, 2), (29, 3), (4, 18),
       (6, 23), (14, 24), (27, 7), (9, 4), (15, 30), (48, 13), (31, 28), (26, 20), (46, 29),
       (39, 5), (12, 17), (49, 28), (16, 6)])
    (imports :=
      [(8, 0o234431120114132310444314140134444410331314330411334340212141120),
       (8, 0o333414130424311340133413210114444310431133140334144330211141320),
       (8, 0o144334310421331440143334210333431430144333310444333440131344410),
       (8, 0o143443310144333410132443410334444330143432310443344440133443410),
       (8, 0o431344440114221310444331140334434430143424310334234430141343310),
       (8, 0o443113340134343410332443330414414340333132130143444310133443410),
       (8, 0o334134430432144340144334310343312430341314430344433430144331410),
       (8, 0o141321310143433410444331440333433430144244310431333440133344310),
       (8, 0o133443410323444330143443210312443430133443110333442330144443310),
       (8, 0o411433340231344120331441330443341340343331430443443440134433410),
       (8, 0o344313430431144440134334310324331330344114230433434440144334310),
       (8, 0o433144340344133330144443410334414430233414320334344330133443310),
       (8, 0o141413310124343410433441240431344340433133340313441330133433110),
       (8, 0o434411340331444330113444310214341120223143120331444230134433310),
       (8, 0o344321130444113440131344410341334330114211410231131120313434330),
       (8, 0o141423310443443440131331410131443310444241340333431430133344310),
       (8, 0o114432310431433140143144310314441430343343130142314410133443410),
       (8, 0o334143430113443310314244130413313140344444130133423410143434310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o334443130413314340114434110234343120141434310343144430314331430),
       (8, 0o143334410433443440341333330414433440431341140314434330143341110),
       (8, 0o431443340343134330413441440431343140313413330443341140134433410),
       (8, 0o143133410434433440331433330414414340131341110443344340143341410),
       (8, 0o141333410433141440131311310443333340144311410433433440141134310),
       (8, 0o134314410334344330144344310413334440333134130414433340144433110),
       (7, 0o431433040143340310144401410342043430130334410103442310),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o313444430314344130441143140314144430133431110334414330244413320),
       (6, 0o434120040431200340312004330120011110100222210),
       (8, 0o413134340434433140332143330414414340333342130444314340133443410),
       (8, 0o314234430443133140333444430443323340144313410434343440143434310),
       (8, 0o223124120334411230143413310433414440313243330414143140311143130),
       (8, 0o413134440114331110432223140414414340331332130444324340341241430),
       (8, 0o413234140431413140331343330244121320241341420114134410313411130),
       (8, 0o433411340343143330114443410343443130144114410331443430133444310),
       (6, 0o414330040114400110334004130430034340100344310),
       (8, 0o441324340344133430431141440113334310244211120414313440133434110),
       (8, 0o122412310431344240414332340413341140343134130142433410134333410),
       (8, 0o134243310331341330114444310413421140132434110133443310131442310),
       (8, 0o133441410133344310443343340143343410133433410431433340144433310),
       (8, 0o141433410434433440133311310434444340113343310443334140143143410),
       (8, 0o134313410314324330444234140134134410323134330143224210144313410),
       (8, 0o131134110344133330434141440313314330114314110414313140413434140),
       (8, 0o134334110114334310341414130343434430413331440434343140314143330),
       (8, 0o141334410341324430414331440434331140133334310344234330144333410),
       (8, 0o131444310343144330314441430413343140134414110334443330134434310),
       (8, 0o431134440311433330431441140413311340134341110434343340143434310),
       (8, 0o134123410343444330143434410423313440433243240313443330144333110),
       (8, 0o143444310133444410333243330143443310133443410334423330134443310),
       (8, 0o431134440321421330144331210343411430144344410434233440141344310),
       (8, 0o314133430414443140133314110243314320213343420133433110143133310),
       (8, 0o314413330341444130433344440133341310243143320213433420134433110),
       (8, 0o343313430442314440313333430414132140214133120443134140144314410),
       (8, 0o331314230441433340143311410331331430142143310444331440123132410),
       (8, 0o344313430314143430333414130144234310414113440323444130143124210),
       (8, 0o311443330413144140443331140343443430343413430413433440134343110),
       (8, 0o113324410343314130344433430414133440134234110244144320144314410),
       (8, 0o113343410431344140134333310441331340344434430333431430144334310)])
    (CycleCode.dead_cons dead481 <|
      CycleCode.dead_cons dead643 <|
      CycleCode.dead_cons dead655 <|
      CycleCode.dead_cons dead711 <|
      CycleCode.dead_cons dead743 <|
      CycleCode.dead_cons dead923 <|
      CycleCode.dead_cons dead1088 <|
      CycleCode.dead_cons dead1199 <|
      CycleCode.dead_cons dead1212 <|
      CycleCode.dead_cons dead1214 <|
      CycleCode.dead_cons dead1244 <|
      CycleCode.dead_cons dead1303 <|
      CycleCode.dead_cons dead1319 <|
      CycleCode.dead_cons dead1365 <|
      CycleCode.dead_cons dead1371 <|
      CycleCode.dead_cons dead1406 <|
      CycleCode.dead_cons dead1415 <|
      CycleCode.dead_cons dead1440 <|
      CycleCode.dead_cons dead1474 <|
      CycleCode.dead_cons dead1497 <|
      CycleCode.dead_cons dead1511 <|
      CycleCode.dead_cons dead1538 <|
      CycleCode.dead_cons dead1576 <|
      CycleCode.dead_cons dead1584 <|
      CycleCode.dead_cons dead1599 <|
      CycleCode.dead_cons dead1641 <|
      CycleCode.dead_cons dead1675 <|
      CycleCode.dead_cons dead1698 <|
      CycleCode.dead_cons dead1729 <|
      CycleCode.dead_cons dead1825 <|
      CycleCode.dead_cons dead1853 <|
      CycleCode.dead_cons dead1864 <|
      CycleCode.dead_cons dead1872 <|
      CycleCode.dead_cons dead1886 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1929 <|
      CycleCode.dead_cons dead1954 <|
      CycleCode.dead_cons dead1963 <|
      CycleCode.dead_cons dead1966 <|
      CycleCode.dead_cons dead1995 <|
      CycleCode.dead_cons dead2000 <|
      CycleCode.dead_cons dead2079 <|
      CycleCode.dead_cons dead2101 <|
      CycleCode.dead_cons dead2130 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2200 <|
      CycleCode.dead_cons dead2220 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2240 <|
      CycleCode.dead_cons dead2242 <|
      CycleCode.dead_cons dead2243 <|
      CycleCode.dead_cons dead2247 <|
      CycleCode.dead_cons dead2249 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
