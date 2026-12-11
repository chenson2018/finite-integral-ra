/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part729
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1181
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1247
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1259
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1300
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1303
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1379
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1399
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1402
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1486
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1491
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1500
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1504
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1582
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1600
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1625
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1698
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1702
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1743
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1850
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1863
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1928
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1963
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1969
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1985
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2034
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2159
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2196
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2214
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2245
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2249
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2253
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2278
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2285
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2287
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2293
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2296
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2304
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2308
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2315
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2322
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2323
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2328
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2341
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2361
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2379
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2385
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2390
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2397
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2417
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2422
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2431
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2439
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2440
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2443
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2445
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2451
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2452
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2453
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2458
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2461
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2464
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2465
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2466
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2468
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2469
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2474
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2475
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2475. -/
def lemmas2475 : List CycleCode.ChunkLemma :=
  [⟨8, 0o344244330132444410341344330131422410142441310214431420134442110, 0, 1, 3, 3,
    [0x01443781065, 0x11200041865, 0x20202756814, 0x30783140657, 0x41134016587, 0x50400786510,
    0x60007624518, 0x71785706241, 0x80054631078, 0x11300058641, 0x91052014678, 0xa1638741605,
    0x10100052687, 0xb1400685701, 0xc1100627480], [0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 7, 9, 5, 10, 11,
    12, 13, 14, 1, 9, 3, 4]⟩,
   ⟨8, 0o413441340333144130441313340133443410143411310241433420134143410, 0, 1, 3, 3,
    [0xd1043710658, 0xe0041763058, 0xf1013507468, 0x100245603871, 0x111012403568, 0x120163704185,
    0x130050176438, 0x140356438210, 0x151040173568], [0, 1, 2, 3, 4, 4, 5, 6, 7, 0, 8, 1]⟩,
   ⟨8, 0o443413440313341430424333140131443210132134310433431340141342310, 0, 1, 4, 4,
    [0xf0002416758, 0x101274512860, 0x160034270158, 0x170153104782, 0x181317538260,
    0x191332518407, 0x1a0376528310, 0xd0072601548, 0xe1070652148, 0x1b1245327801, 0x1c0070321458],
    [0, 1, 2, 2, 3, 4, 5, 6, 5, 7, 8, 9, 10, 7, 8]⟩,
   ⟨8, 0o443334340134314410314233330441134140112334410444121140334312430, 0, 1, 3, 1,
    [0x50200652804, 0x1d1320748156, 0x1e1457281604, 0x1f1472185640, 0x201226571804,
    0x210321658740, 0x220300568704, 0x231106245387, 0x11300058640, 0x240608402653, 0x251005643278,
    0x261140236587, 0x270164205387, 0x281678165204, 0x290124560187, 0x2a0036214078,
    0x2b0132416087], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 0, 9, 1, 10, 11, 12, 13, 6, 14, 15, 15, 16,
    16]⟩,
   ⟨8, 0o434344340434311340314314330412134140342434130334132430431112340, 0, 1, 1, 4,
    [0x51200532816, 0x1e0437280516, 0x1f0472083561, 0x10300038561, 0x200225370816, 0x211320538761,
    0x2c1574862153, 0x221300358716, 0x2d1115632487, 0x2e1628743561, 0x2b1142605187,
    0x2f1114256387, 0x2a1045206178, 0x301436581742, 0x280678053216, 0x311162531487,
    0x291126351087], [0, 0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 12, 13, 14, 15, 7, 16]⟩,
   ⟨8, 0o444313140134331410334124330441334340313134430143311110411233440, 0, 1, 1, 1,
    [0x320000425318, 0x331164275183, 0x291137562084], [0, 1, 2]⟩,
   ⟨8, 0o222222120434411240331422330443124340343241430312143430411213140, 0, 1, 1, 4,
    [0x320300268407, 0x320300248607, 0x341252631874, 0x221300528316, 0x351465381274,
    0x360124567183, 0x370516842573, 0x381786132574], [0, 0, 1, 2, 1, 3, 4, 5, 6, 7]⟩,
   ⟨8, 0o311134130413143140333141130424313340214313220114414110313434130, 0, 1, 2, 1,
    [0x390303458601, 0x320000305478, 0x390305638401, 0x3a1065301478, 0x3b0131456087,
    0x3c1025360418], [0, 0, 1, 2, 2, 1, 3, 4, 0, 1, 2, 2, 1, 3, 5]⟩,
   ⟨8, 0o134214210143311310334434430443123340141134410344143430421311440, 0, 1, 3, 3,
    [0x3d0648172503, 0x11300028361, 0x3e0175302184, 0x3f0201352846, 0x401546803215,
    0x411471582403, 0x420052736148, 0x430076210458, 0x440357248316, 0x450350148627,
    0x460781253046, 0x471361048532, 0xb1500865123, 0x50300168532], [0, 1, 2, 2, 1, 3, 4, 5, 6, 7,
    8, 9, 10, 11, 9, 12, 13, 13]⟩,
   ⟨8, 0o443331440234113420344333330444434440113314410331134130143343310, 0, 1, 4, 3,
    [0x11100010385, 0x480107136584, 0x491176135084, 0x4a0120645187, 0x4b1557840123,
    0x4c1146701385, 0x11400085471, 0x4d1563845701, 0x4e1437485601, 0x4f0030756148, 0x501364758310,
    0x510070641258, 0x520007461358, 0x531071304658], [0, 0, 0, 1, 2, 0, 0, 3, 4, 5, 6, 7, 6, 8, 6,
    9, 6, 10, 11, 0, 0, 0, 0, 0, 12, 6, 5, 6, 13]⟩]

/-- The networks of the lemmas of part 2475 are well formed and occur in no representation. -/
theorem dead2475 : ∀ p ∈ lemmas2475.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas729.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1181.map (fun l => (l.n, l.code)),
       lemmas1247.map (fun l => (l.n, l.code)),
       lemmas1259.map (fun l => (l.n, l.code)),
       lemmas1300.map (fun l => (l.n, l.code)),
       lemmas1303.map (fun l => (l.n, l.code)),
       lemmas1379.map (fun l => (l.n, l.code)),
       lemmas1399.map (fun l => (l.n, l.code)),
       lemmas1402.map (fun l => (l.n, l.code)),
       lemmas1486.map (fun l => (l.n, l.code)),
       lemmas1491.map (fun l => (l.n, l.code)),
       lemmas1500.map (fun l => (l.n, l.code)),
       lemmas1504.map (fun l => (l.n, l.code)),
       lemmas1576.map (fun l => (l.n, l.code)),
       lemmas1582.map (fun l => (l.n, l.code)),
       lemmas1600.map (fun l => (l.n, l.code)),
       lemmas1625.map (fun l => (l.n, l.code)),
       lemmas1698.map (fun l => (l.n, l.code)),
       lemmas1702.map (fun l => (l.n, l.code)),
       lemmas1743.map (fun l => (l.n, l.code)),
       lemmas1850.map (fun l => (l.n, l.code)),
       lemmas1863.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1928.map (fun l => (l.n, l.code)),
       lemmas1963.map (fun l => (l.n, l.code)),
       lemmas1969.map (fun l => (l.n, l.code)),
       lemmas1985.map (fun l => (l.n, l.code)),
       lemmas2034.map (fun l => (l.n, l.code)),
       lemmas2159.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2196.map (fun l => (l.n, l.code)),
       lemmas2214.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2245.map (fun l => (l.n, l.code)),
       lemmas2249.map (fun l => (l.n, l.code)),
       lemmas2253.map (fun l => (l.n, l.code)),
       lemmas2278.map (fun l => (l.n, l.code)),
       lemmas2285.map (fun l => (l.n, l.code)),
       lemmas2287.map (fun l => (l.n, l.code)),
       lemmas2293.map (fun l => (l.n, l.code)),
       lemmas2296.map (fun l => (l.n, l.code)),
       lemmas2304.map (fun l => (l.n, l.code)),
       lemmas2308.map (fun l => (l.n, l.code)),
       lemmas2315.map (fun l => (l.n, l.code)),
       lemmas2322.map (fun l => (l.n, l.code)),
       lemmas2323.map (fun l => (l.n, l.code)),
       lemmas2328.map (fun l => (l.n, l.code)),
       lemmas2341.map (fun l => (l.n, l.code)),
       lemmas2361.map (fun l => (l.n, l.code)),
       lemmas2379.map (fun l => (l.n, l.code)),
       lemmas2385.map (fun l => (l.n, l.code)),
       lemmas2390.map (fun l => (l.n, l.code)),
       lemmas2397.map (fun l => (l.n, l.code)),
       lemmas2417.map (fun l => (l.n, l.code)),
       lemmas2422.map (fun l => (l.n, l.code)),
       lemmas2431.map (fun l => (l.n, l.code)),
       lemmas2439.map (fun l => (l.n, l.code)),
       lemmas2440.map (fun l => (l.n, l.code)),
       lemmas2443.map (fun l => (l.n, l.code)),
       lemmas2445.map (fun l => (l.n, l.code)),
       lemmas2451.map (fun l => (l.n, l.code)),
       lemmas2452.map (fun l => (l.n, l.code)),
       lemmas2453.map (fun l => (l.n, l.code)),
       lemmas2458.map (fun l => (l.n, l.code)),
       lemmas2461.map (fun l => (l.n, l.code)),
       lemmas2464.map (fun l => (l.n, l.code)),
       lemmas2465.map (fun l => (l.n, l.code)),
       lemmas2466.map (fun l => (l.n, l.code)),
       lemmas2468.map (fun l => (l.n, l.code)),
       lemmas2469.map (fun l => (l.n, l.code)),
       lemmas2474.map (fun l => (l.n, l.code))])
    (refs :=
      [(45, 11), (23, 5), (36, 25), (29, 4), (15, 30), (30, 0), (71, 1), (42, 22), (17, 6),
       (54, 4), (9, 18), (33, 22), (41, 0), (48, 8), (71, 3), (43, 20), (42, 5), (24, 10),
       (51, 20), (34, 7), (8, 29), (42, 6), (27, 13), (50, 4), (44, 4), (2, 24), (3, 16), (5, 0),
       (7, 12), (13, 3), (21, 9), (40, 6), (31, 2), (47, 21), (1, 16), (12, 5), (28, 14), (55, 4),
       (35, 17), (20, 12), (38, 4), (71, 5), (22, 30), (25, 7), (11, 15), (19, 23), (18, 6),
       (32, 16), (4, 17), (14, 20), (6, 15), (37, 20), (0, 16), (39, 9), (71, 6), (0, 8), (49, 5),
       (69, 0), (10, 23), (10, 31), (71, 7), (56, 27), (68, 16), (70, 10), (16, 19), (52, 18),
       (60, 20), (53, 29), (64, 3), (46, 15), (71, 10), (26, 6), (65, 8), (68, 5), (61, 9),
       (66, 27), (62, 25), (57, 26), (58, 10), (59, 3), (71, 11), (67, 11), (63, 16), (61, 17)])
    (imports :=
      [(8, 0o131134410243223320134431410441313340134324410334241330143334310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o134431410414123340431444140143344310143311410331243430143433310),
       (8, 0o334314130412242340114344110433432140443124340134433410412443340),
       (8, 0o123234210314433230133443110344324330144343410334344430123434310),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o341441330344444430431441440312244330313441130311442130334423130),
       (8, 0o314124430331144130443334340313111430343213130424433440144313210),
       (8, 0o314344430311443130244344120422131440143444210334432430143413310),
       (8, 0o134413310124334310133444210133444310433133340413343340134443110),
       (8, 0o121322310134443210334431330143434310314244430312443130333344130),
       (6, 0o414330040114400110334004130430034340100344310),
       (6, 0o344130030344100430314004430130014110400314340),
       (8, 0o144343110334433430143114310134434410314443330443314140213144420),
       (8, 0o333144430144133310443113440343314430344413430134313410243134320),
       (8, 0o341143430343141430113411410433413140433413340433443340141143310),
       (8, 0o434143340314113330433444140333114330144413310433143440133414310),
       (8, 0o241343420431114440313431330413431140341413130423143440144341210),
       (8, 0o344343330431414440331114330413131340344441130333113430234114320),
       (8, 0o131344210134433310143431310434434440333443330144344310123343410),
       (8, 0o344213130331144430113344310414321140333113130243434320114433410),
       (8, 0o344134330144134410134344410313114330343314130424333440134413210),
       (8, 0o114232410334142130134414310434324340134314310342444330142134410),
       (8, 0o233444420321441330113443210444341140323443430314444230141433110),
       (8, 0o444333140334133430233444320314234330143313110443344440113423410),
       (8, 0o124112310334441230413434340311414130231143120342441330331341430),
       (8, 0o441343440331341430412331340314331130144432110323434430141334210),
       (8, 0o314423130233144120133244310144343310134213410333424330114434310),
       (8, 0o441334340231434420131241310434331340134341310424324340134434210),
       (8, 0o343133430414443440413333140314414130133343110213434320143343110),
       (8, 0o331214430413344340134331110134423310141134310344434430144341410),
       (8, 0o432334440313433330121142110134433210144341310434314440143444310),
       (8, 0o434313340131334310322444330314431230141132110443344440134441410),
       (8, 0o434134440121413310144344210243311420233344420334133330143433310),
       (6, 0o144330010444300440133004410330034330100333310),
       (8, 0o331424430441333340331141430434441340133231310444314340243443420),
       (7, 0o431343040143340310443201440341033430140433410103421410),
       (8, 0o431234440141331310434331440334321330142334310444334440141332410),
       (8, 0o133443410323444330143443210312443430133443110333442330144443310),
       (8, 0o334144430413433340441334140323313430114441210334333130143334310),
       (8, 0o233344420131444310123413310143431210344443430334443430144144310),
       (8, 0o443443340331133430132443310414441340333412130143344310233443420),
       (8, 0o411423340313444130444331140134143410134244310333434330134314310),
       (8, 0o141423310443443440131331410131443310444241340333431430133344310),
       (8, 0o313334430341243130413443440413331140434323140434443340143434310),
       (8, 0o413423340313444130344333130434443440113244310333434130234343320),
       (8, 0o131434410134343310344331330344244430133334410344434330143323410),
       (8, 0o244133320144323410344334430314414430343334130143234410133343410),
       (8, 0o311343430331344130444431340313331430324434130333443230144334310),
       (8, 0o433144340344133330144443410334414430233414320334344330133443310),
       (6, 0o434120040431200340312004330120011110100222210),
       (8, 0o443143340334133430131443310344414330144411410113344410233444120),
       (8, 0o134312410344423330313244430312334130324143130232222220243434320),
       (8, 0o333132430413124340234233120342313330424314440232222220244334320),
       (8, 0o414233340332344130424334340214422220222334120443434240234342420),
       (8, 0o143342410234424420341213330432434440123441310232222220244143320),
       (8, 0o231322420133324310343241330442333440123233410242222220244433420),
       (7, 0o432341040311340330244102120221031420340434230301411430),
       (8, 0o344314230431412440313124330441231140331143430124111310222221220),
       (8, 0o143342110414314440313213130442134140323433430212122220314113130),
       (8, 0o421121340433413240433131340413413340442243140311113430133342110),
       (8, 0o134431410331133330434444340132241310441314340331342430143421310),
       (8, 0o322143430334443230114342310443114140314444430333433130143414310),
       (8, 0o413431140443331140313433430413143140143333110421343440411313240),
       (8, 0o331334430114411310441431140133434410134341310434143340341344330),
       (8, 0o344132230344433430334444430134414310331344330132344310123441310),
       (8, 0o433143140113344310214413120344113130143434410333444430114113310),
       (8, 0o114243310311413130344444130434321440133444310313144330133433110),
       (8, 0o343134130141241410441333440143411410134321410434433340111344310),
       (8, 0o343114330413142440331343130144413310443111440314434430132443110),
       (8, 0o341132430344431430414431440333114130143344310112343410441313140),
       (8, 0o113314410344334130144133410143334410143134410434313440144333310),
       (8, 0o413334440134413110113343310443434140243343420434133440143443310),
       (8, 0o314332430132434110141434310344332430434341440332344330144334310),
       (8, 0o314431330343144130321444430343343230344311430311443430134434110),
       (8, 0o334443330243144320434144440333343330144414310413413440134434110),
       (8, 0o443331440341342430314133430143431110144334410331413430142344310),
       (8, 0o314234130133441110111344310443323140344341430314433430111434110),
       (8, 0o431334140413331340144331110143433410244334420414333440111344110),
       (8, 0o334414130433144340441314340233143420134111310434433340114114310),
       (8, 0o432131440444333340314132430134414110143334310141314410143343410),
       (8, 0o443134140341334430311243430443311140333331430444323340114433410),
       (8, 0o443133440341341430344313430142111410133334410443432340141113410),
       (8, 0o143433110113144410433333140344343330444313440213434420114334110)])
    (CycleCode.dead_cons dead729 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1181 <|
      CycleCode.dead_cons dead1247 <|
      CycleCode.dead_cons dead1259 <|
      CycleCode.dead_cons dead1300 <|
      CycleCode.dead_cons dead1303 <|
      CycleCode.dead_cons dead1379 <|
      CycleCode.dead_cons dead1399 <|
      CycleCode.dead_cons dead1402 <|
      CycleCode.dead_cons dead1486 <|
      CycleCode.dead_cons dead1491 <|
      CycleCode.dead_cons dead1500 <|
      CycleCode.dead_cons dead1504 <|
      CycleCode.dead_cons dead1576 <|
      CycleCode.dead_cons dead1582 <|
      CycleCode.dead_cons dead1600 <|
      CycleCode.dead_cons dead1625 <|
      CycleCode.dead_cons dead1698 <|
      CycleCode.dead_cons dead1702 <|
      CycleCode.dead_cons dead1743 <|
      CycleCode.dead_cons dead1850 <|
      CycleCode.dead_cons dead1863 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1928 <|
      CycleCode.dead_cons dead1963 <|
      CycleCode.dead_cons dead1969 <|
      CycleCode.dead_cons dead1985 <|
      CycleCode.dead_cons dead2034 <|
      CycleCode.dead_cons dead2159 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2196 <|
      CycleCode.dead_cons dead2214 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2245 <|
      CycleCode.dead_cons dead2249 <|
      CycleCode.dead_cons dead2253 <|
      CycleCode.dead_cons dead2278 <|
      CycleCode.dead_cons dead2285 <|
      CycleCode.dead_cons dead2287 <|
      CycleCode.dead_cons dead2293 <|
      CycleCode.dead_cons dead2296 <|
      CycleCode.dead_cons dead2304 <|
      CycleCode.dead_cons dead2308 <|
      CycleCode.dead_cons dead2315 <|
      CycleCode.dead_cons dead2322 <|
      CycleCode.dead_cons dead2323 <|
      CycleCode.dead_cons dead2328 <|
      CycleCode.dead_cons dead2341 <|
      CycleCode.dead_cons dead2361 <|
      CycleCode.dead_cons dead2379 <|
      CycleCode.dead_cons dead2385 <|
      CycleCode.dead_cons dead2390 <|
      CycleCode.dead_cons dead2397 <|
      CycleCode.dead_cons dead2417 <|
      CycleCode.dead_cons dead2422 <|
      CycleCode.dead_cons dead2431 <|
      CycleCode.dead_cons dead2439 <|
      CycleCode.dead_cons dead2440 <|
      CycleCode.dead_cons dead2443 <|
      CycleCode.dead_cons dead2445 <|
      CycleCode.dead_cons dead2451 <|
      CycleCode.dead_cons dead2452 <|
      CycleCode.dead_cons dead2453 <|
      CycleCode.dead_cons dead2458 <|
      CycleCode.dead_cons dead2461 <|
      CycleCode.dead_cons dead2464 <|
      CycleCode.dead_cons dead2465 <|
      CycleCode.dead_cons dead2466 <|
      CycleCode.dead_cons dead2468 <|
      CycleCode.dead_cons dead2469 <|
      CycleCode.dead_cons dead2474 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
