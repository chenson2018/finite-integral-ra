/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part787
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part858
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1245
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1405
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1407
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1448
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1465
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1511
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1531
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1541
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1595
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1712
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1732
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1825
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1863
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1938
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2051
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2191
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2193
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2194
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2195
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2199
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2222
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2239
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2254
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2267
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2280
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2288
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2292
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2305
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2306
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2309
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2323
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2334
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2341
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2345
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2362
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2365
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2376
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2378
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2384
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2385
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2389
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2399
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2407
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2408
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2412
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2417
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2422
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2424
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2425
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2426
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2431
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2437
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2440
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2442
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2448
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2451
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2452
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2453
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2455
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2458
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2459
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2460
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2461
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2463
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2463. -/
def lemmas2463 : List CycleCode.ChunkLemma :=
  [⟨8, 0o434313240333441330123434310431133240343143330343441430321313430, 0, 1, 1, 3,
    [0x00264153872, 0x10167401283, 0x20020614738, 0x30032176408, 0x40668207314, 0x50164702183,
    0x60668431027, 0x71516804732, 0x80371068245], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8]⟩,
   ⟨8, 0o231414220331444330434431340431441340131144310334441330124341310, 0, 1, 4, 3,
    [0x91678542106, 0xa0107251386, 0xb1781456072, 0xc1250613872, 0xd0272651804, 0xe0564850132,
    0xf0125701486], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o313243430143423110344433430331423430124444310133241210143344310, 0, 1, 3, 3,
    [0x100110257384, 0x111780576214, 0x121456281470, 0x130204765821, 0x140785603714,
    0x150785064712, 0x160220735841, 0x170648537210], [0, 0, 1, 2, 3, 4, 5, 6, 7, 3, 5]⟩,
   ⟨8, 0o334342430134424310313334330412134140321443130222232220444311240, 0, 1, 3, 4,
    [0x181176534281, 0x191512834765, 0x1a1300758640, 0x1b1043065728, 0x1c0341078256,
    0x1d0403784562], [0, 1, 2, 3, 4, 5, 2]⟩,
   ⟨8, 0o114222210344134130344134430114224410313214130342314130424323440, 0, 1, 3, 3,
    [0x1e1550813276, 0x1f0367048251, 0x201105614782, 0x211780215367, 0x221450287613,
    0x231135701286], [0, 1, 2, 3, 1, 2, 4, 5]⟩,
   ⟨8, 0o143124310113332410332143130411413340143232110224311420332443230, 0, 1, 4, 4,
    [0x240016304278, 0x230154201783, 0x1e0540815723, 0x210780714532, 0x251061034278], [0, 0, 1, 2,
    3, 4, 4]⟩,
   ⟨8, 0o214312420112232110343444130344332430131123410332344330142431310, 0, 1, 4, 3,
    [0x261201743825, 0x271785174260, 0x281405284710, 0x290207251846, 0x2a1648532710,
    0x2b1780324157, 0x2c0403481275, 0x2d1565840172, 0x2e0787021364, 0x2f0523804175,
    0x301400084375, 0x311300148765, 0x320410584627, 0x331648231057, 0x340501872346,
    0x351000325748], [0, 1, 0, 2, 1, 3, 2, 4, 5, 5, 6, 7, 6, 8, 9, 10, 11, 9, 12, 13, 7, 13, 12,
    7, 14, 15, 11, 12]⟩,
   ⟨8, 0o411234340334114130441431340131424410123311310414141240334343130, 0, 1, 4, 4,
    [0x361414687502, 0x371783720541, 0x380216457820, 0x390781746502, 0x3a0547816520,
    0x3b0274516802], [0, 1, 1, 2, 3, 4, 5, 3, 5]⟩,
   ⟨8, 0o143414410144331410411333440343444130313131430124333110141343210, 0, 1, 3, 4,
    [0x3c0405781364, 0x3d0553817642, 0x300300038176, 0x3e1678531046, 0x300100056384,
    0x3f1257346810, 0x400434781065, 0x301400083472, 0x411340138756, 0x421005634178,
    0x430570854631, 0x441304658713, 0x451036405178, 0x460668705413, 0x1a0100752384], [0, 1, 2, 3,
    4, 0, 5, 6, 7, 8, 7, 9, 10, 11, 12, 13, 14]⟩,
   ⟨8, 0o334344430144133310343414430323334430114413210314343130143134110, 0, 1, 3, 4,
    [0x300300058631, 0x301100056087, 0x470073154608, 0x480560812743, 0x491345768301,
    0x4a1056317048, 0x4b0403784156, 0x300100010387, 0x4c0140351786, 0x4d0785476210,
    0x4e0367138450, 0x300200031865, 0x4f1334618705, 0x500678463105, 0x510041065378], [0, 1, 2, 3,
    4, 5, 6, 3, 0, 7, 8, 2, 9, 10, 11, 12, 0, 13, 1, 14, 7, 7]⟩]

/-- The networks of the lemmas of part 2463 are well formed and occur in no representation. -/
theorem dead2463 : ∀ p ∈ lemmas2463.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas787.map (fun l => (l.n, l.code)),
       lemmas858.map (fun l => (l.n, l.code)),
       lemmas1245.map (fun l => (l.n, l.code)),
       lemmas1405.map (fun l => (l.n, l.code)),
       lemmas1407.map (fun l => (l.n, l.code)),
       lemmas1448.map (fun l => (l.n, l.code)),
       lemmas1465.map (fun l => (l.n, l.code)),
       lemmas1511.map (fun l => (l.n, l.code)),
       lemmas1531.map (fun l => (l.n, l.code)),
       lemmas1540.map (fun l => (l.n, l.code)),
       lemmas1541.map (fun l => (l.n, l.code)),
       lemmas1595.map (fun l => (l.n, l.code)),
       lemmas1712.map (fun l => (l.n, l.code)),
       lemmas1732.map (fun l => (l.n, l.code)),
       lemmas1825.map (fun l => (l.n, l.code)),
       lemmas1863.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1938.map (fun l => (l.n, l.code)),
       lemmas2051.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2191.map (fun l => (l.n, l.code)),
       lemmas2193.map (fun l => (l.n, l.code)),
       lemmas2194.map (fun l => (l.n, l.code)),
       lemmas2195.map (fun l => (l.n, l.code)),
       lemmas2199.map (fun l => (l.n, l.code)),
       lemmas2222.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2239.map (fun l => (l.n, l.code)),
       lemmas2254.map (fun l => (l.n, l.code)),
       lemmas2267.map (fun l => (l.n, l.code)),
       lemmas2280.map (fun l => (l.n, l.code)),
       lemmas2288.map (fun l => (l.n, l.code)),
       lemmas2292.map (fun l => (l.n, l.code)),
       lemmas2305.map (fun l => (l.n, l.code)),
       lemmas2306.map (fun l => (l.n, l.code)),
       lemmas2309.map (fun l => (l.n, l.code)),
       lemmas2323.map (fun l => (l.n, l.code)),
       lemmas2334.map (fun l => (l.n, l.code)),
       lemmas2341.map (fun l => (l.n, l.code)),
       lemmas2345.map (fun l => (l.n, l.code)),
       lemmas2362.map (fun l => (l.n, l.code)),
       lemmas2365.map (fun l => (l.n, l.code)),
       lemmas2376.map (fun l => (l.n, l.code)),
       lemmas2378.map (fun l => (l.n, l.code)),
       lemmas2384.map (fun l => (l.n, l.code)),
       lemmas2385.map (fun l => (l.n, l.code)),
       lemmas2389.map (fun l => (l.n, l.code)),
       lemmas2399.map (fun l => (l.n, l.code)),
       lemmas2407.map (fun l => (l.n, l.code)),
       lemmas2408.map (fun l => (l.n, l.code)),
       lemmas2412.map (fun l => (l.n, l.code)),
       lemmas2417.map (fun l => (l.n, l.code)),
       lemmas2422.map (fun l => (l.n, l.code)),
       lemmas2424.map (fun l => (l.n, l.code)),
       lemmas2425.map (fun l => (l.n, l.code)),
       lemmas2426.map (fun l => (l.n, l.code)),
       lemmas2431.map (fun l => (l.n, l.code)),
       lemmas2437.map (fun l => (l.n, l.code)),
       lemmas2440.map (fun l => (l.n, l.code)),
       lemmas2442.map (fun l => (l.n, l.code)),
       lemmas2448.map (fun l => (l.n, l.code)),
       lemmas2451.map (fun l => (l.n, l.code)),
       lemmas2452.map (fun l => (l.n, l.code)),
       lemmas2453.map (fun l => (l.n, l.code)),
       lemmas2455.map (fun l => (l.n, l.code)),
       lemmas2458.map (fun l => (l.n, l.code)),
       lemmas2459.map (fun l => (l.n, l.code)),
       lemmas2460.map (fun l => (l.n, l.code)),
       lemmas2461.map (fun l => (l.n, l.code))])
    (refs :=
      [(48, 17), (33, 22), (30, 19), (37, 26), (31, 30), (36, 0), (67, 31), (15, 25), (21, 2),
       (68, 4), (60, 2), (64, 13), (29, 10), (57, 13), (5, 9), (22, 14), (35, 6), (42, 23),
       (68, 7), (63, 6), (46, 25), (61, 14), (17, 23), (66, 10), (10, 4), (50, 9), (26, 22),
       (67, 2), (20, 12), (0, 3), (47, 28), (44, 15), (45, 10), (67, 20), (42, 27), (49, 14),
       (51, 14), (51, 15), (67, 23), (3, 22), (43, 19), (14, 0), (18, 27), (38, 28), (41, 13),
       (56, 10), (1, 13), (65, 28), (16, 5), (12, 27), (52, 5), (41, 12), (1, 25), (19, 0),
       (62, 17), (59, 21), (67, 30), (53, 31), (54, 0), (55, 10), (7, 21), (11, 17), (7, 22),
       (39, 26), (6, 19), (2, 30), (66, 15), (9, 17), (25, 14), (40, 7), (68, 12), (4, 22),
       (67, 7), (27, 9), (58, 9), (32, 3), (23, 9), (24, 5), (8, 17), (34, 4), (13, 13), (28, 27)])
    (imports :=
      [(8, 0o343334430114243410443333140213334420133323110414433340143333110),
       (8, 0o431443340423143340113241210341343130334413430133421310133434310),
       (8, 0o443313140131231410434343340134331310444124340323334430111434210),
       (8, 0o343343330314341430341333130442234440314431430143432110131324410),
       (8, 0o341434330114432410413331140233144120334343330444333340132314410),
       (8, 0o341444330413134440213131120431343140323413330344311230134333410),
       (8, 0o433414440333121330411343340433343140333111330424233340141433210),
       (8, 0o344143430414343440131134110124314310334431230413414340443334140),
       (8, 0o324114330343314230114134410343313130444134440334113430134334310),
       (8, 0o341132230111431410333441130413411340443343140132343410321443330),
       (8, 0o233114420134442310431143340433314340334141330214413320142434110),
       (8, 0o421133140133134210343141330444313440323313430243314220114433410),
       (8, 0o443414340311324430311233130443441140231131420334223330134341310),
       (8, 0o123442110443433240341433430433443440311441330412343140413341140),
       (8, 0o313441430344143130143443410343444430113413410331443130143443310),
       (8, 0o413334440334433130241123320144434410134341410334314330143244310),
       (8, 0o114323110334434130441134340144334410213241420333314130114333310),
       (8, 0o431114340434413340113341310434414140323143330144134210133443410),
       (8, 0o133341410322344330114343210431432140141434310431431440344441330),
       (8, 0o443333140343131430311433430114233110444311140233344420111324310),
       (8, 0o413143140134143110333243330441414340223413420333421230113443310),
       (8, 0o432113240313144330344132130432413440313114330343412130124343410),
       (8, 0o341423130443341440211331420413243140434231140333433330111324310),
       (8, 0o333331430414233340414433140212434120434324140131342310143344310),
       (8, 0o444331240134312410144344310341234430132334410121131310322422230),
       (8, 0o232222420141334310131332410343121330344231430442333440144314410),
       (6, 0o414330040114400110334004130430034340100344310),
       (8, 0o314431330131442110343244330143141410443343440311423430132413110),
       (8, 0o214413320424232140432344240143344310144122410343333430132434410),
       (8, 0o143134210324143430143343210114214410331313130134434310423421340),
       (8, 0o411331440434323140411431340142434110423331440211242220143343110),
       (8, 0o144413310241212420234344420313441330143124110433133440132443310),
       (8, 0o433224340414133340431313140324424330341211230424334440133141210),
       (8, 0o414123440334432130434124340114214310341244130323314430142221210),
       (8, 0o431141340342334330321441430214312220122431110431344240134432310),
       (8, 0o324143330141324210222214420334311230444432340313224430134134110),
       (8, 0o343124430321314430341133230423411440133231210214113320144343110),
       (8, 0o424141340431233240432434340311411330144422110231341420133344310),
       (8, 0o134134310234443320342114330413414440213342120114413110433143140),
       (8, 0o144112310314413430234414120312314330314144130242142120233134420),
       (7, 0o414133040131440110444304340334011430230344320103434310),
       (8, 0o434143240112342310331424130433112340343431330123443410122213210),
       (8, 0o344333430131443410341334330144131410144341410233434420143314310),
       (8, 0o331344430144133310144341410344134430343414430324334430143413210),
       (8, 0o134134410313134330144434110342113430324314430134342210144314310),
       (8, 0o121242210143314210134431410433323340134434310242143320124334410),
       (8, 0o144312110412324440311234130312432130334131130232222320114344310),
       (8, 0o143431310113334410413233140314443130443333140241324420134343410),
       (5, 0o114400010434000140430004340100044310),
       (7, 0o143323010342430430131403410134032310210241320103344110),
       (8, 0o143433210443234440131313410324343330144321210223334420124134210),
       (8, 0o134344310324312330144414210413434440132434110334143330132142310),
       (8, 0o144313210323343430144124210134233410142134310323414430123222210),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o113334310441334140234313420143131310144334410414333440134114110),
       (8, 0o142312310214312420441132140114334410434131140332114330132334310),
       (8, 0o114444310334114130413344340111344110333413130244131320134433410),
       (8, 0o413134240411434140141333110344311430341341430314334430124331110),
       (8, 0o131343410344133330413241440144334110314413430133324110143434310),
       (8, 0o114413310413343140433314140143443310241133420423433440133141210),
       (8, 0o343131430443114440344133430411113440133314110431111340444313340),
       (8, 0o143414110114433410433113140433144340131143310434313340413111340),
       (8, 0o433334140333411330144313310144333410144344410314134430311134130),
       (8, 0o313134430341133130431143440314311330441311140344314430143431410),
       (8, 0o341134130313444430344141130433413440133344310134413310114443310),
       (8, 0o344143330144341410133444410131314310133433310313441330131433110),
       (8, 0o414313440113433110334134130413133340444144140333313430143314310),
       (8, 0o414314440334131130114244310411334140433114140434321340141433310),
       (8, 0o314431430331444130131434310334141330132341310331444330144312310),
       (8, 0o344113230311413430334444130413411340431144140333143330123441310),
       (8, 0o411143440134342110443441340341314430431433440333441330142431310),
       (8, 0o343434130143441410433143440311143330431343140344411330311411430),
       (8, 0o343134430311434430433113140343111330421343440434313240344111330),
       (8, 0o433144440412313340414333140134412110143434310314134430143343110),
       (8, 0o133414210344431330143413410314344430334143130444344340121134410),
       (8, 0o443311340313144430144333110142433410334114430431432340134344310),
       (8, 0o333341430411433340413443140432131140443443340331342430143413310),
       (8, 0o113444310331341130442333340344441430133432410314434330131343110),
       (8, 0o334141330431434340143414310134411410133443310331344330134143310),
       (8, 0o431143340343344330414411440331313130144434310343441430134134410),
       (8, 0o143344310113433410433333140433133340144443310144333410133314410),
       (8, 0o334334430134144310314434330143134110433314440334443330144313310)])
    (CycleCode.dead_cons dead787 <|
      CycleCode.dead_cons dead858 <|
      CycleCode.dead_cons dead1245 <|
      CycleCode.dead_cons dead1405 <|
      CycleCode.dead_cons dead1407 <|
      CycleCode.dead_cons dead1448 <|
      CycleCode.dead_cons dead1465 <|
      CycleCode.dead_cons dead1511 <|
      CycleCode.dead_cons dead1531 <|
      CycleCode.dead_cons dead1540 <|
      CycleCode.dead_cons dead1541 <|
      CycleCode.dead_cons dead1595 <|
      CycleCode.dead_cons dead1712 <|
      CycleCode.dead_cons dead1732 <|
      CycleCode.dead_cons dead1825 <|
      CycleCode.dead_cons dead1863 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1938 <|
      CycleCode.dead_cons dead2051 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2191 <|
      CycleCode.dead_cons dead2193 <|
      CycleCode.dead_cons dead2194 <|
      CycleCode.dead_cons dead2195 <|
      CycleCode.dead_cons dead2199 <|
      CycleCode.dead_cons dead2222 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2239 <|
      CycleCode.dead_cons dead2254 <|
      CycleCode.dead_cons dead2267 <|
      CycleCode.dead_cons dead2280 <|
      CycleCode.dead_cons dead2288 <|
      CycleCode.dead_cons dead2292 <|
      CycleCode.dead_cons dead2305 <|
      CycleCode.dead_cons dead2306 <|
      CycleCode.dead_cons dead2309 <|
      CycleCode.dead_cons dead2323 <|
      CycleCode.dead_cons dead2334 <|
      CycleCode.dead_cons dead2341 <|
      CycleCode.dead_cons dead2345 <|
      CycleCode.dead_cons dead2362 <|
      CycleCode.dead_cons dead2365 <|
      CycleCode.dead_cons dead2376 <|
      CycleCode.dead_cons dead2378 <|
      CycleCode.dead_cons dead2384 <|
      CycleCode.dead_cons dead2385 <|
      CycleCode.dead_cons dead2389 <|
      CycleCode.dead_cons dead2399 <|
      CycleCode.dead_cons dead2407 <|
      CycleCode.dead_cons dead2408 <|
      CycleCode.dead_cons dead2412 <|
      CycleCode.dead_cons dead2417 <|
      CycleCode.dead_cons dead2422 <|
      CycleCode.dead_cons dead2424 <|
      CycleCode.dead_cons dead2425 <|
      CycleCode.dead_cons dead2426 <|
      CycleCode.dead_cons dead2431 <|
      CycleCode.dead_cons dead2437 <|
      CycleCode.dead_cons dead2440 <|
      CycleCode.dead_cons dead2442 <|
      CycleCode.dead_cons dead2448 <|
      CycleCode.dead_cons dead2451 <|
      CycleCode.dead_cons dead2452 <|
      CycleCode.dead_cons dead2453 <|
      CycleCode.dead_cons dead2455 <|
      CycleCode.dead_cons dead2458 <|
      CycleCode.dead_cons dead2459 <|
      CycleCode.dead_cons dead2460 <|
      CycleCode.dead_cons dead2461 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
