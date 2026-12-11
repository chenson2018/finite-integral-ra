/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part76
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part136
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part155
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part367
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part376
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part407
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part443
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part446
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part466
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part492
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part499
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part500
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part508
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part578
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part614
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part731
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part768
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part772
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1063
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1112
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1127
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1133
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1136
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1137
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1308
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1310
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1349
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1359
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1362
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1364
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1378
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1474
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1488
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1536
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1599
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1626
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1656
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1668
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1742
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1758
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1908
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1947
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1998
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1999
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2029
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2033
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2043
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2045
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2056
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2067
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2076
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2082
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2093
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2094
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2098
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2108
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2118
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2122
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2126
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2128
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2133
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2139
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2140
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2143
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2144
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2148
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2155
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2156
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2160
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2161
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2162
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2163
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2163. -/
def lemmas2163 : List CycleCode.ChunkLemma :=
  [⟨8, 0o331134130413434340112421110333413130144342310434343440114244310, 0, 1, 3, 3,
    [0x01400082410, 0x11562835410, 0x21403586710, 0x30221503846, 0x40562835401, 0x01100037586,
    0x50410583264, 0x60638264501, 0x70343528160, 0x81406783152, 0x90150317286, 0xa1421385064,
    0xb0783426501, 0xc0456483210], [0, 1, 1, 2, 3, 3, 3, 4, 5, 6, 6, 0, 7, 7, 7, 8, 8, 8, 9, 10,
    11, 11, 12, 12, 2, 13, 13, 13]⟩,
   ⟨8, 0o434144140413332340341344130432413440142431310214332420112442110, 0, 1, 4, 4,
    [0xd0628560437, 0xe1041750268, 0xf1524836750, 0x100350648273, 0x110053216478, 0x00100007284,
    0x121556843712], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o411434340333134130213141320214143120423313140444314240134413410, 0, 1, 2, 4,
    [0x131207625841, 0x140437682501, 0x150075230168, 0x160784265710, 0x170565823410,
    0x180783726501, 0x191562857310, 0x1a0156273480], [0, 1, 2, 3, 1, 2, 4, 1, 5, 0, 5, 6, 3, 5, 6,
    7]⟩,
   ⟨7, 0o134423010334340330131404310143044310410231440103443110, 0, 1, 4, 4, [0x1b1657432061,
    0x1c1123461075, 0x1d1514765032, 0x1e0136412075, 0x1f0130612475, 0x201120136574,
    0x00100002175], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o313214430313431130314433130234423120344144330134344410141344310, 0, 1, 4, 3,
    [0x211343608157, 0x220336018475, 0x00300038510, 0x231452680134, 0x240786521034,
    0x250410384657, 0x260204136875, 0x270242016835, 0x280410684375, 0x220032105748,
    0x291628430157, 0x2a0618562043, 0x2b0417480635, 0x2c0130157284], [0, 1, 2, 3, 4, 5, 6, 7, 8,
    9, 2, 2, 10, 0, 11, 12, 13]⟩,
   ⟨8, 0o141413310231224420133341310433141340143123310443233440134413410, 0, 1, 3, 2,
    [0x2d0043521608, 0x2e1451682340, 0x2f1003274158, 0x301350348621, 0x311171503482,
    0x321247253801, 0x330784725310, 0x341062304518, 0x351004652318], [0, 1, 2, 2, 3, 4, 5, 6, 7,
    8, 8]⟩,
   ⟨8, 0o112434310243314120132442410131343310134332310444141340134434410, 0, 1, 3, 3,
    [0x361050631278, 0x370036521708, 0x381112034587, 0x01300038261, 0x391220136857,
    0x3a1061057438, 0x3b0262031857, 0x3c1608253617, 0x3d1123156780], [0, 1, 1, 0, 2, 3, 4, 5, 4,
    5, 6, 7, 8]⟩,
   ⟨8, 0o134112410133444310341344330114313410313141130322434130144433210, 0, 1, 3, 2,
    [0x3e1534856210, 0x3f0216503824, 0x400115432086, 0x410230146852, 0x420331608542,
    0x431334568120, 0x441565834120, 0x450668143502, 0x461024560318, 0x470050761348,
    0x481365438701, 0x491668513402, 0x4a1256437801], [0, 1, 2, 3, 4, 5, 6, 6, 6, 7, 8, 9, 10, 11,
    11, 12]⟩,
   ⟨8, 0o113433410222421120434343240424342340113344210413234140341433130, 0, 1, 4, 4,
    [0x01200057831, 0x4b0557840213, 0x4c1628407531, 0x4d0270452831, 0x4e1628075431,
    0x4a1375138402, 0x4f0242057813], [0, 0, 1, 1, 1, 2, 3, 2, 4, 5, 5, 5, 0, 0, 6, 6, 6]⟩,
   ⟨8, 0o411433440332113130234341320122442310343314230413132440443443140, 0, 1, 3, 3,
    [0x4a0375028316, 0x500541835720], [0, 1, 1]⟩,
   ⟨7, 0o141332010333410430413201340414033140430343140302124330, 0, 1, 4, 4, [0x510220143756,
    0x80541735206, 0x521647021356, 0x91304527631, 0x531772463105, 0x540647103265], [0, 1, 2, 3, 4,
    5]⟩,
   ⟨8, 0o231132420341344330141331410341311430341331430312431430244331120, 0, 1, 2, 3,
    [0x551565814023, 0x560367358214, 0x570016743528, 0x400143250186, 0x581537865421,
    0x591214562803, 0x330505862314, 0x5a1658627341, 0x5b0525836714], [0, 1, 2, 3, 3, 4, 5, 6, 7,
    8]⟩,
   ⟨8, 0o131443310133344310334411330443143340144434410333443430234114320, 0, 1, 2, 4,
    [0x5c0658034276, 0x5d1783562074, 0x5e0262053847], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 2163 are well formed and occur in no representation. -/
theorem dead2163 : ∀ p ∈ lemmas2163.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas76.map (fun l => (l.n, l.code)),
       lemmas136.map (fun l => (l.n, l.code)),
       lemmas155.map (fun l => (l.n, l.code)),
       lemmas367.map (fun l => (l.n, l.code)),
       lemmas376.map (fun l => (l.n, l.code)),
       lemmas407.map (fun l => (l.n, l.code)),
       lemmas443.map (fun l => (l.n, l.code)),
       lemmas446.map (fun l => (l.n, l.code)),
       lemmas466.map (fun l => (l.n, l.code)),
       lemmas492.map (fun l => (l.n, l.code)),
       lemmas498.map (fun l => (l.n, l.code)),
       lemmas499.map (fun l => (l.n, l.code)),
       lemmas500.map (fun l => (l.n, l.code)),
       lemmas508.map (fun l => (l.n, l.code)),
       lemmas578.map (fun l => (l.n, l.code)),
       lemmas614.map (fun l => (l.n, l.code)),
       lemmas731.map (fun l => (l.n, l.code)),
       lemmas768.map (fun l => (l.n, l.code)),
       lemmas772.map (fun l => (l.n, l.code)),
       lemmas1063.map (fun l => (l.n, l.code)),
       lemmas1112.map (fun l => (l.n, l.code)),
       lemmas1127.map (fun l => (l.n, l.code)),
       lemmas1133.map (fun l => (l.n, l.code)),
       lemmas1136.map (fun l => (l.n, l.code)),
       lemmas1137.map (fun l => (l.n, l.code)),
       lemmas1308.map (fun l => (l.n, l.code)),
       lemmas1310.map (fun l => (l.n, l.code)),
       lemmas1349.map (fun l => (l.n, l.code)),
       lemmas1359.map (fun l => (l.n, l.code)),
       lemmas1362.map (fun l => (l.n, l.code)),
       lemmas1364.map (fun l => (l.n, l.code)),
       lemmas1378.map (fun l => (l.n, l.code)),
       lemmas1474.map (fun l => (l.n, l.code)),
       lemmas1488.map (fun l => (l.n, l.code)),
       lemmas1536.map (fun l => (l.n, l.code)),
       lemmas1599.map (fun l => (l.n, l.code)),
       lemmas1626.map (fun l => (l.n, l.code)),
       lemmas1656.map (fun l => (l.n, l.code)),
       lemmas1668.map (fun l => (l.n, l.code)),
       lemmas1742.map (fun l => (l.n, l.code)),
       lemmas1758.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1908.map (fun l => (l.n, l.code)),
       lemmas1947.map (fun l => (l.n, l.code)),
       lemmas1998.map (fun l => (l.n, l.code)),
       lemmas1999.map (fun l => (l.n, l.code)),
       lemmas2029.map (fun l => (l.n, l.code)),
       lemmas2033.map (fun l => (l.n, l.code)),
       lemmas2043.map (fun l => (l.n, l.code)),
       lemmas2045.map (fun l => (l.n, l.code)),
       lemmas2056.map (fun l => (l.n, l.code)),
       lemmas2067.map (fun l => (l.n, l.code)),
       lemmas2076.map (fun l => (l.n, l.code)),
       lemmas2082.map (fun l => (l.n, l.code)),
       lemmas2093.map (fun l => (l.n, l.code)),
       lemmas2094.map (fun l => (l.n, l.code)),
       lemmas2098.map (fun l => (l.n, l.code)),
       lemmas2108.map (fun l => (l.n, l.code)),
       lemmas2118.map (fun l => (l.n, l.code)),
       lemmas2122.map (fun l => (l.n, l.code)),
       lemmas2126.map (fun l => (l.n, l.code)),
       lemmas2128.map (fun l => (l.n, l.code)),
       lemmas2133.map (fun l => (l.n, l.code)),
       lemmas2139.map (fun l => (l.n, l.code)),
       lemmas2140.map (fun l => (l.n, l.code)),
       lemmas2143.map (fun l => (l.n, l.code)),
       lemmas2144.map (fun l => (l.n, l.code)),
       lemmas2148.map (fun l => (l.n, l.code)),
       lemmas2155.map (fun l => (l.n, l.code)),
       lemmas2156.map (fun l => (l.n, l.code)),
       lemmas2160.map (fun l => (l.n, l.code)),
       lemmas2161.map (fun l => (l.n, l.code)),
       lemmas2162.map (fun l => (l.n, l.code))])
    (refs :=
      [(41, 5), (8, 7), (26, 23), (6, 22), (28, 17), (32, 2), (5, 28), (3, 0), (72, 1), (55, 28),
       (27, 22), (2, 30), (0, 23), (65, 2), (37, 5), (48, 29), (61, 24), (72, 0), (70, 19),
       (9, 28), (22, 3), (34, 20), (72, 3), (7, 5), (56, 7), (22, 4), (4, 7), (62, 10), (68, 20),
       (59, 1), (72, 4), (72, 5), (60, 2), (11, 31), (12, 0), (40, 15), (10, 20), (12, 1),
       (12, 2), (36, 23), (12, 3), (72, 6), (40, 19), (13, 22), (19, 31), (63, 3), (54, 8),
       (44, 29), (23, 5), (39, 1), (72, 7), (72, 8), (21, 27), (20, 14), (66, 4), (25, 6),
       (45, 29), (47, 2), (72, 9), (35, 13), (42, 21), (30, 31), (24, 15), (31, 30), (17, 15),
       (46, 1), (29, 3), (46, 4), (46, 2), (50, 2), (71, 8), (1, 20), (69, 19), (46, 3), (72, 11),
       (49, 29), (57, 27), (64, 6), (64, 7), (58, 2), (16, 6), (52, 23), (53, 4), (67, 3),
       (51, 9), (43, 4), (14, 7), (38, 9), (15, 0), (46, 13), (33, 27), (15, 1), (18, 16),
       (72, 13), (18, 17)])
    (imports :=
      [(5, 0o114400010434000140430004340100044310),
       (8, 0o314314330112434110413444140143332110132143410434343340134432310),
       (7, 0o144133010134320410134404310443014340310334430103243110),
       (8, 0o423113440414333240211143120434414140333131330443314340143443410),
       (8, 0o413414340112334110334333130134442310124134310434334240134344310),
       (8, 0o143443310234344420312413330314444130133432110433444340134143310),
       (8, 0o413314440114133110432343140144334310143112410244334420143433410),
       (8, 0o313431430114434110214423120144344110343344430311344430444233140),
       (8, 0o314312430414433140113444110344134130311143430332344130243411320),
       (8, 0o214323420411334140411434140443331140343231430143343410144333410),
       (8, 0o311243430343144130313441430443323140231413420333443330144431310),
       (8, 0o344113330313144430311434130423413140443111240243443420134343410),
       (8, 0o411124240113434110433341140443313340144243410434333440124434310),
       (8, 0o213131420114212110443433140213414420421323140441143240142341410),
       (8, 0o234341220341243330413324440313431130123423110421433240123243210),
       (8, 0o421431140231343220211131320413241140332331130411413340313322130),
       (8, 0o443113440244112420113433410234414120222113320413144240142342110),
       (8, 0o413433140143411110233443420324443330144343210413144440211444120),
       (8, 0o344344130314344430112334110332434130131432310334432330214341320),
       (8, 0o433321140341213330141443410421331440221221220131141210313431330),
       (8, 0o431413240433134340113431310222443120344113230413342440124344110),
       (8, 0o134344110314132330444124140323134430142414210344313430112212410),
       (8, 0o221224220132141210133441310343422330114213410434443140121444310),
       (8, 0o311333430231214120213421320414431140223323120413144240144243110),
       (8, 0o222112420443132240341342430134413410343111330412334440142443110),
       (8, 0o114344310244333120212324420111334110334432130244331320133234410),
       (8, 0o331122430143314310341241430412313440223231120312122230244433120),
       (8, 0o144331410141333410143414410143331410133333410411343340243133120),
       (8, 0o143311310133444410413443340243133120134143410331443330134414310),
       (8, 0o132413310444314340313122430143344110343133430413113440134233110),
       (8, 0o414133340324341130134134210414314340124334110443414240131334410),
       (8, 0o344113330311444430243414120414311440324143130333444230134134310),
       (8, 0o131334410144333310324311430341134230114334410444331140243114420),
       (8, 0o213134420431312140124443310314311230444334140334144430142434310),
       (8, 0o344122130134133410144434310344414430133214410332344330113343310),
       (8, 0o341431430314144430214411120344144130133314410331444330244113320),
       (8, 0o411343140343131130443131440133333410144413310443313440211334420),
       (8, 0o143434410444134440323123430123344210133313210334313330144233310),
       (8, 0o414144340421133140433444240332111330433413340334342330133413310),
       (8, 0o344112330314134430114434110334414130433114340342344330134343410),
       (8, 0o133444410144443310413333440111344110233443120214431320143333110),
       (8, 0o344413130113441410233444120331243330143143310333441430111423310),
       (8, 0o343114430124413410343313230411314440333143130444131340243133420),
       (8, 0o443134440314321430141233110423314440143331210334223430141333310),
       (8, 0o441233240134344410441341340143324410133331410433433340124433310),
       (8, 0o413331240314132130332413130424134340212312220411344140322112130),
       (8, 0o421441340223341220421431240122443210143431210341442430131343410),
       (8, 0o434113440133343310143414310143213410412133440423443140143122210),
       (8, 0o341124430414331440331131130444414340112231410224314120341342230),
       (8, 0o434312140413423340341144130414333440331141130442214340113431410),
       (8, 0o141341410133144410413331340413433140143413110421433440144343210),
       (8, 0o324112330131431210144334310314411430334144130432334340131344310),
       (8, 0o213422120134433110434333340131444310144244310412331440213344120),
       (8, 0o133341410414344340221233120444134240133431410331424330244313320),
       (8, 0o324321430331344230414144340413331140334234130411413340144434110),
       (8, 0o331344430231144320241441320434131440413411340314444130344413130),
       (8, 0o314134330314244130343444130141314410122323410114441210334432130),
       (8, 0o331442430133434310414331340414343140121444110432334240144331310),
       (8, 0o132134110133144310344342330114113410233314120134434310114413310),
       (8, 0o343132130414423440413433140313414130344343130142243410113344410),
       (8, 0o433331440331143330214343320423131140443314240111433410343413130),
       (8, 0o132443310444333340313412430213344120133433110143343310433133440),
       (8, 0o113441410244134120411243440114344110333411130421324340144433210),
       (8, 0o431123440143143310443131440332313430431213340123412310143331210),
       (8, 0o341312430341431430113231410331331130224143320342321230141334410),
       (8, 0o311314330134342110442331340343134430414132440124433110132314210),
       (8, 0o133141310412343340411343140343212130323431430311433230133423110),
       (8, 0o134114410443314340114134410333313130244134320414113440244334120),
       (8, 0o134433310134413310312444330114444110314342130413144140233444120),
       (8, 0o143314410214333420413133140133134110433133340414313340243313120),
       (8, 0o113244410444131140133443410343324330414413440134343110241434320),
       (8, 0o431343340441333340121441410433431240142431310143343410133442410),
       (8, 0o144113310434434440123434310314114230342143130323344430134312210),
       (8, 0o313443330123344110434313240131443310144434310413431440234144120),
       (8, 0o143443410441333440133433410134141310132433310423344340143312210),
       (8, 0o114443310334334130141444310324444430133431210413344340134443110),
       (8, 0o121431310134433210443331340334444430134343310441334340133344410),
       (8, 0o431314340341433330421441440433331240114141310444343140133434410),
       (8, 0o114321310314433130334444130143434310344244430331343430133444310),
       (8, 0o234314420143241310444334440113333410334124130444433340141334410),
       (8, 0o231212420343344330114331410343323130144134410342433430144334410),
       (8, 0o341413330324412430314431230443444140231144420313143330132341110),
       (8, 0o121434310343123230443121440334443430134313310414214340133244110),
       (8, 0o411433240143344110334241430142143310134334410433422340124414310),
       (8, 0o132414310443342340314342430432143140413134340334432130132413310),
       (8, 0o413334140241413120412133440124331110434342240114114310413334140),
       (8, 0o213134420131321110443433340213111420133333110344243330141313410),
       (8, 0o421433340241331220113321410314341130434333140123334310131234210),
       (8, 0o141344310124142410112341210434334140114412310314434130432434140),
       (8, 0o143442310133244410411433340433143140314421330242443120134314410),
       (8, 0o141431410331344430421331340443441240112331410431433140144342310),
       (8, 0o143333410243331420411333440114333110244331120213334420141334110),
       (8, 0o113343110211332120413343140414331140413433140433334140112433310),
       (8, 0o112421410441333140131442410431441340433231340411341340143443110),
       (8, 0o341323130341344430142131410313331430144232110333413430114334310)])
    (CycleCode.dead_cons dead76 <|
      CycleCode.dead_cons dead136 <|
      CycleCode.dead_cons dead155 <|
      CycleCode.dead_cons dead367 <|
      CycleCode.dead_cons dead376 <|
      CycleCode.dead_cons dead407 <|
      CycleCode.dead_cons dead443 <|
      CycleCode.dead_cons dead446 <|
      CycleCode.dead_cons dead466 <|
      CycleCode.dead_cons dead492 <|
      CycleCode.dead_cons dead498 <|
      CycleCode.dead_cons dead499 <|
      CycleCode.dead_cons dead500 <|
      CycleCode.dead_cons dead508 <|
      CycleCode.dead_cons dead578 <|
      CycleCode.dead_cons dead614 <|
      CycleCode.dead_cons dead731 <|
      CycleCode.dead_cons dead768 <|
      CycleCode.dead_cons dead772 <|
      CycleCode.dead_cons dead1063 <|
      CycleCode.dead_cons dead1112 <|
      CycleCode.dead_cons dead1127 <|
      CycleCode.dead_cons dead1133 <|
      CycleCode.dead_cons dead1136 <|
      CycleCode.dead_cons dead1137 <|
      CycleCode.dead_cons dead1308 <|
      CycleCode.dead_cons dead1310 <|
      CycleCode.dead_cons dead1349 <|
      CycleCode.dead_cons dead1359 <|
      CycleCode.dead_cons dead1362 <|
      CycleCode.dead_cons dead1364 <|
      CycleCode.dead_cons dead1378 <|
      CycleCode.dead_cons dead1474 <|
      CycleCode.dead_cons dead1488 <|
      CycleCode.dead_cons dead1536 <|
      CycleCode.dead_cons dead1599 <|
      CycleCode.dead_cons dead1626 <|
      CycleCode.dead_cons dead1656 <|
      CycleCode.dead_cons dead1668 <|
      CycleCode.dead_cons dead1742 <|
      CycleCode.dead_cons dead1758 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1908 <|
      CycleCode.dead_cons dead1947 <|
      CycleCode.dead_cons dead1998 <|
      CycleCode.dead_cons dead1999 <|
      CycleCode.dead_cons dead2029 <|
      CycleCode.dead_cons dead2033 <|
      CycleCode.dead_cons dead2043 <|
      CycleCode.dead_cons dead2045 <|
      CycleCode.dead_cons dead2056 <|
      CycleCode.dead_cons dead2067 <|
      CycleCode.dead_cons dead2076 <|
      CycleCode.dead_cons dead2082 <|
      CycleCode.dead_cons dead2093 <|
      CycleCode.dead_cons dead2094 <|
      CycleCode.dead_cons dead2098 <|
      CycleCode.dead_cons dead2108 <|
      CycleCode.dead_cons dead2118 <|
      CycleCode.dead_cons dead2122 <|
      CycleCode.dead_cons dead2126 <|
      CycleCode.dead_cons dead2128 <|
      CycleCode.dead_cons dead2133 <|
      CycleCode.dead_cons dead2139 <|
      CycleCode.dead_cons dead2140 <|
      CycleCode.dead_cons dead2143 <|
      CycleCode.dead_cons dead2144 <|
      CycleCode.dead_cons dead2148 <|
      CycleCode.dead_cons dead2155 <|
      CycleCode.dead_cons dead2156 <|
      CycleCode.dead_cons dead2160 <|
      CycleCode.dead_cons dead2161 <|
      CycleCode.dead_cons dead2162 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
