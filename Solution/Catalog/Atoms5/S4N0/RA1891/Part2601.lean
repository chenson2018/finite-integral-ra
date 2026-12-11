/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part483
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part574
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part617
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part643
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part803
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part819
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part931
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part974
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part982
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part983
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part985
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part988
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1248
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1269
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1492
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1519
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1522
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1588
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1719
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1734
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1919
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1939
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2034
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2063
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2188
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2208
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2210
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2211
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2215
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2220
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2223
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2225
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2226
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2241
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2256
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2258
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2267
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2271
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2342
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2395
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2399
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2408
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2414
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2429
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2434
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2435
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2473
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2501
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2508
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2510
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2519
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2542
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2543
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2557
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2558
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2560
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2577
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2578
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2582
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2586
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2587
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2589
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2590
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2591
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2593
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2594
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2598
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2599
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2600
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2601
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2601. -/
def lemmas2601 : List CycleCode.ChunkLemma :=
  [⟨8, 0o123144410343243230311113430341413130334421430234411320343144330, 0, 1, 2, 2,
    [0x01163074185, 0x11313428670, 0x20037164058, 0x30153106784, 0x40140731685, 0x51014763058,
    0x60234150867, 0x71143675180, 0x80014735068, 0x91031670458, 0xa1214305867, 0xb0230756841,
    0xc0440382716, 0xd0441380675, 0xe0053716048, 0xf1432087416, 0x101156703184, 0x110061370548,
    0x120786043175, 0x130061243708, 0x140105143786, 0x150231402876, 0x161372468103,
    0x170231504876, 0x181301548376, 0x190001537648, 0x1a0463180475, 0x1b1006475138,
    0x1c1037650148, 0x1d1400481576, 0x1e1424783061, 0x1f0067031248, 0x201041362708,
    0x211070354168, 0x220001645738, 0x230017326048, 0x240784103675], [0, 1, 2, 3, 4, 5, 6, 1, 7,
    8, 9, 10, 11, 12, 13, 14, 15, 16, 12, 17, 15, 12, 18, 19, 20, 21, 19, 22, 21, 0, 23, 2, 3, 4,
    5, 6, 24, 7, 8, 9, 10, 11, 25, 26, 27, 28, 29, 30, 13, 14, 31, 16, 30, 17, 31, 30, 18, 32, 33,
    34, 32, 20, 35, 32, 36, 35, 23, 3, 24, 11, 26, 27, 29, 13, 14, 16, 17, 18]⟩,
   ⟨7, 0o143133010413230440344303130144013410340324430103334410, 0, 1, 2, 4, [0x251103516274,
    0x260031056427, 0x271647265130, 0x280617406253, 0x291563705214], [0, 1, 2, 3, 4]⟩,
   ⟨8, 0o141343210443242440332111430413133340342422130423413440222112220, 0, 1, 3, 3,
    [0x2a1313068547, 0x2b1170461583, 0x2c1781635074, 0x2d0173160485, 0x2e0315608347,
    0x2f1400087351, 0x301200063815, 0x310247326851, 0x320447682351, 0x331781536074,
    0x340231025846], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 3, 5]⟩,
   ⟨8, 0o133342410443143340214233420413333140434414140132423310143334310, 0, 1, 2, 3,
    [0x351107126583, 0x361463780512, 0x370658703621, 0x380205123876, 0x391252736810,
    0x3a0557831026, 0x3b0413786250, 0x3c0223765810, 0x2f1200076853], [0, 0, 1, 2, 3, 4, 1, 4, 5,
    6, 7, 8]⟩,
   ⟨8, 0o243314220411143440343343130444331440331113430134434310423431340, 0, 1, 3, 3,
    [0x3d1001623458, 0x3e1648521706, 0x3f0648036512, 0x400310328564, 0x410104713285,
    0x2f1300038021, 0x421500840321], [0, 1, 2, 3, 3, 4, 5, 6]⟩,
   ⟨8, 0o133414410433214340431113340434443340333121330444114340244143420, 0, 1, 3, 2,
    [0x430434286705, 0x421300508467, 0x441536847205, 0x2f0200067850, 0x420500837605,
    0x451337628405, 0x461423786405, 0x471556872340, 0x480668342705, 0x490784173650,
    0x4a1015467308, 0x4b0441687305, 0x4c0372638405, 0x4d0400085376, 0x4e0061035748,
    0x300200034825, 0x2f0100050284, 0x4f1276351804, 0x500658371604, 0x511576831540,
    0x521046750138, 0x531436581740, 0x541147156283], [0, 1, 2, 3, 4, 5, 6, 7, 8, 1, 9, 10, 11, 12,
    13, 14, 15, 15, 15, 16, 17, 18, 13, 19, 20, 21, 22]⟩,
   ⟨8, 0o143344410243444420112223410413333140344442130334423430244234320, 0, 1, 2, 3,
    [0x551313428760, 0x561504832716, 0x571012340678, 0x581243762810, 0x591234726810,
    0x5a1274231860], [0, 1, 1, 2, 3, 4, 2, 5]⟩,
   ⟨8, 0o443133340134144410334443330414414340133314110113444310234443120, 0, 1, 2, 3,
    [0x561503847516, 0x581234567810, 0x571017430658, 0x591243576810, 0x551314378560,
    0x5a1253741860, 0x300200075842, 0x2f0100021485], [0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 6, 4,
    7]⟩,
   ⟨8, 0o341342430434324440331231330141434310121431410232221220144341310, 0, 1, 4, 4,
    [0x5b0051024768, 0x5c0782054716, 0x5d1618546207, 0x5e1786254107, 0x5f1354178620,
    0x601014702568, 0x610105127486, 0x621101542786, 0x630252146870, 0x4d0400087632], [0, 1, 2, 3,
    4, 5, 6, 7, 8, 2, 3, 4, 5, 9, 9, 9]⟩]

/-- The networks of the lemmas of part 2601 are well formed and occur in no representation. -/
theorem dead2601 : ∀ p ∈ lemmas2601.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas483.map (fun l => (l.n, l.code)),
       lemmas574.map (fun l => (l.n, l.code)),
       lemmas617.map (fun l => (l.n, l.code)),
       lemmas643.map (fun l => (l.n, l.code)),
       lemmas803.map (fun l => (l.n, l.code)),
       lemmas819.map (fun l => (l.n, l.code)),
       lemmas931.map (fun l => (l.n, l.code)),
       lemmas974.map (fun l => (l.n, l.code)),
       lemmas982.map (fun l => (l.n, l.code)),
       lemmas983.map (fun l => (l.n, l.code)),
       lemmas985.map (fun l => (l.n, l.code)),
       lemmas988.map (fun l => (l.n, l.code)),
       lemmas1248.map (fun l => (l.n, l.code)),
       lemmas1269.map (fun l => (l.n, l.code)),
       lemmas1492.map (fun l => (l.n, l.code)),
       lemmas1519.map (fun l => (l.n, l.code)),
       lemmas1522.map (fun l => (l.n, l.code)),
       lemmas1588.map (fun l => (l.n, l.code)),
       lemmas1719.map (fun l => (l.n, l.code)),
       lemmas1734.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1919.map (fun l => (l.n, l.code)),
       lemmas1939.map (fun l => (l.n, l.code)),
       lemmas2034.map (fun l => (l.n, l.code)),
       lemmas2063.map (fun l => (l.n, l.code)),
       lemmas2188.map (fun l => (l.n, l.code)),
       lemmas2208.map (fun l => (l.n, l.code)),
       lemmas2210.map (fun l => (l.n, l.code)),
       lemmas2211.map (fun l => (l.n, l.code)),
       lemmas2215.map (fun l => (l.n, l.code)),
       lemmas2220.map (fun l => (l.n, l.code)),
       lemmas2223.map (fun l => (l.n, l.code)),
       lemmas2225.map (fun l => (l.n, l.code)),
       lemmas2226.map (fun l => (l.n, l.code)),
       lemmas2241.map (fun l => (l.n, l.code)),
       lemmas2256.map (fun l => (l.n, l.code)),
       lemmas2258.map (fun l => (l.n, l.code)),
       lemmas2267.map (fun l => (l.n, l.code)),
       lemmas2271.map (fun l => (l.n, l.code)),
       lemmas2342.map (fun l => (l.n, l.code)),
       lemmas2395.map (fun l => (l.n, l.code)),
       lemmas2399.map (fun l => (l.n, l.code)),
       lemmas2408.map (fun l => (l.n, l.code)),
       lemmas2414.map (fun l => (l.n, l.code)),
       lemmas2429.map (fun l => (l.n, l.code)),
       lemmas2434.map (fun l => (l.n, l.code)),
       lemmas2435.map (fun l => (l.n, l.code)),
       lemmas2473.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2501.map (fun l => (l.n, l.code)),
       lemmas2508.map (fun l => (l.n, l.code)),
       lemmas2510.map (fun l => (l.n, l.code)),
       lemmas2519.map (fun l => (l.n, l.code)),
       lemmas2542.map (fun l => (l.n, l.code)),
       lemmas2543.map (fun l => (l.n, l.code)),
       lemmas2557.map (fun l => (l.n, l.code)),
       lemmas2558.map (fun l => (l.n, l.code)),
       lemmas2560.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2577.map (fun l => (l.n, l.code)),
       lemmas2578.map (fun l => (l.n, l.code)),
       lemmas2582.map (fun l => (l.n, l.code)),
       lemmas2586.map (fun l => (l.n, l.code)),
       lemmas2587.map (fun l => (l.n, l.code)),
       lemmas2589.map (fun l => (l.n, l.code)),
       lemmas2590.map (fun l => (l.n, l.code)),
       lemmas2591.map (fun l => (l.n, l.code)),
       lemmas2593.map (fun l => (l.n, l.code)),
       lemmas2594.map (fun l => (l.n, l.code)),
       lemmas2598.map (fun l => (l.n, l.code)),
       lemmas2599.map (fun l => (l.n, l.code)),
       lemmas2600.map (fun l => (l.n, l.code))])
    (refs :=
      [(61, 2), (36, 28), (65, 5), (7, 19), (61, 3), (65, 6), (32, 11), (38, 9), (35, 1),
       (61, 11), (32, 12), (4, 31), (54, 13), (19, 7), (44, 21), (55, 21), (7, 25), (44, 22),
       (19, 8), (30, 18), (37, 5), (34, 26), (59, 9), (15, 28), (15, 29), (40, 9), (7, 14),
       (45, 16), (37, 4), (14, 22), (54, 14), (37, 3), (31, 15), (60, 9), (52, 20), (51, 7),
       (71, 1), (17, 21), (71, 2), (57, 14), (49, 14), (68, 1), (69, 4), (0, 15), (25, 23),
       (71, 3), (26, 0), (20, 5), (58, 6), (1, 9), (3, 2), (26, 21), (16, 6), (28, 2), (63, 22),
       (18, 5), (13, 10), (67, 4), (22, 12), (67, 5), (71, 4), (23, 22), (41, 18), (43, 19),
       (33, 5), (71, 11), (62, 0), (70, 2), (39, 9), (24, 25), (8, 21), (71, 12), (53, 4),
       (53, 14), (52, 24), (50, 4), (69, 13), (48, 0), (56, 13), (29, 6), (9, 25), (5, 4),
       (21, 3), (6, 19), (64, 11), (46, 3), (42, 10), (47, 9), (71, 22), (12, 18), (27, 10),
       (11, 17), (66, 0), (71, 14), (71, 15), (11, 20), (11, 21), (10, 13), (2, 16), (71, 16)])
    (imports :=
      [(8, 0o441331440314411430334211130432234340114344310211122120241124120),
       (8, 0o412233440441413140313432430123421110132343210143143310343342430),
       (8, 0o133341110413422340413123140433233140431443340121213310212221220),
       (8, 0o111322310343113130344211430342433430124214410432122240133144310),
       (8, 0o433141340443321340141223410331113430421431340131221210331211330),
       (8, 0o133441210434341340113223310444244140311433430121424110421221240),
       (8, 0o331413130134143310132441310143244310234112420123443310113424210),
       (8, 0o434412340411413340143144110232341420121143310242112220233431420),
       (8, 0o143134210333442430124123310143113210132344410324413330222212220),
       (8, 0o441341140334112430143411310342234430312413430421142140412122240),
       (8, 0o144123310434234440311414330124314110442221240223344420134132210),
       (8, 0o411313340413243140214341120343133130144124410423433440133414210),
       (8, 0o431431440423433340231331220122143310422341240411332240443312140),
       (8, 0o131443310323441330243111220214243420341443130133414410231121320),
       (8, 0o121313210133432210414311340431233140342144330423331440122122210),
       (8, 0o432144440413322340233442120212213320431433140134242310342421330),
       (8, 0o421112440144323210313341430342314130424133440212232220143434110),
       (8, 0o431334240343112330141321410423133440142311210334133430122212310),
       (8, 0o121224410343413230443411440313323430311243130414143140243131120),
       (8, 0o424313140213432220434314140334233330142144310423334440212122220),
       (8, 0o134442310131223310134244310332441330123424310112222210233443120),
       (8, 0o334321330132244310442344340324332430142222210221434420134432210),
       (8, 0o341133130321244430321341230234411220222321320443434240314442430),
       (8, 0o314311330131244110132234310424331340134122210411424340134334110),
       (8, 0o413233440112433110431243140144322310131341410143324310143431410),
       (8, 0o314434230134412110123314310133244210132343310414133340122122110),
       (8, 0o341341330324311430231411220214134320441431140331144430231111320),
       (8, 0o433143240314342330441413140231114420111431310423441140222111220),
       (8, 0o141344210123342410443321240114133410432433140124434310122212210),
       (7, 0o324134030114430210213204120133014110240343320104323410),
       (8, 0o332442230414331340213132120221244120344433230442311440321324430),
       (8, 0o133424210414432340433423140333244330212243320424343140122222210),
       (8, 0o143343210432342440441323340214132420342431130323434430222212220),
       (8, 0o312431130313442130144422110414143440132344110321444330212212220),
       (8, 0o334144230411432340431324140333211330211441320124333110222221220),
       (8, 0o432431240141432310334322430234241320342344330421334440222222220),
       (8, 0o222221320143433210334412430434123340311244330131344110233111320),
       (8, 0o341432430134124410214131320443344140143314410132213410144333310),
       (8, 0o441331240123434410333421230143233310413343440411343140124223110),
       (8, 0o433334440141322310144133410144431410214334420314214130342344130),
       (8, 0o441332440123412410344431230343433430113344410312143130142343110),
       (8, 0o444114340231134420213344320431411140423113340434331240334443330),
       (8, 0o323414430241434220241123420133141410122141310434313240144212310),
       (8, 0o211432420122142110344231230331442430143314310242421420142343410),
       (8, 0o411142340331244130432131340424311340134422210212414320134334110),
       (8, 0o331211430432413340423311340243422220131143410431133340143141310),
       (8, 0o142343310411334440233412120321231330142433210433341440134122310),
       (5, 0o114400010434000140430004340100044310), (5, 0o413300040134000110430003340100034310),
       (8, 0o141443310341143430331341430212441320344411130433432440133444310),
       (8, 0o144143310124343410323444230114314210324433130343444230133434410),
       (8, 0o414142340133244110431344340424313340213421220212434120134433110),
       (8, 0o423334340241334220213123420211231120434333140414311340434224140),
       (8, 0o314442330231424120132444310132341310314442330212242120134434110),
       (8, 0o411433140423143140234231220214243320414314140233424120113324310),
       (8, 0o133144210122323310431423240433112340343431330144243410123213410),
       (8, 0o313424330241134120133243410424141340233213220234324320134413310),
       (8, 0o341322430331214430412231340424331140134222210422124340144334210),
       (8, 0o311234430132441110432231340344322330114342410334424130141334310),
       (8, 0o323412130313414230114343110333243130143144310432133440314423330),
       (8, 0o441431340331434430131241310434341340123341310321324230134433210),
       (8, 0o344143430314344430111334110434214140331431330413434340144321110),
       (8, 0o343344130124143410443333240114134410333413130224434320413313240),
       (8, 0o134134410324132330134434210143314310441314440334343430142331310),
       (8, 0o431334440133433310324141330231433220114344310434311140143444310),
       (8, 0o324133430344443230431144440313314330324341130233413220143434310),
       (6, 0o143340010433300440143003310440033440100433410),
       (8, 0o431343340313344330121411110143333210144431410433443440134134310),
       (8, 0o413344440341233130131443410443331340134421410314343330143434110),
       (8, 0o344134430113434410214334120143113110344344430334333430144314310),
       (8, 0o411243140314344130314341130434424140433434340333434330114443310),
       (8, 0o344143130312443430311344130134312110443441340343434430313433430),
       (8, 0o133214410211433320434333140334421330141144310434334440143341310),
       (8, 0o424213340434344240431124340413424340333131130443413340134243410),
       (8, 0o131342210334414330443331340143434410333443430422133340424343240),
       (8, 0o431344440124321310113441210413134140443433140334243430141413310),
       (8, 0o114134310234341120343444330143314410131333410444443340131431410),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o143413410231442420314433330344141130342144430313444430142312110),
       (8, 0o134333410431134340441434340111331410223311120433341240344333330),
       (8, 0o133141410112434310433343140414312340124443110431334240444434340),
       (8, 0o113344310341343130122343410443431240132432410314433330333442130),
       (8, 0o443333340133141410433333340114433310244313120423434440131344210),
       (8, 0o441433440331143430414311340213441120332314130433433340343142330),
       (8, 0o433443340341133330113243410314441130234413120343324330133444410),
       (8, 0o344433230341443430124344410133441210132344310133433310323442330),
       (8, 0o423432340231443220311433330443441140343341430312443430333343130),
       (8, 0o434233440414332340334414130434124340332334330113344310342112130),
       (8, 0o343114430444133440131333410333314330244111320424333440243334220),
       (8, 0o344413330413144440313334130324443130333113230423434340234343220),
       (8, 0o434311340134234310442344340314334430432122140321334330334432230),
       (8, 0o231344420121224310344441230443131440133424410314243330144413110),
       (8, 0o144314210314423430344144130342434430113144410234212120223443320),
       (8, 0o321221230121331210431431240433121340434231340431343340321314330),
       (8, 0o131233210434234340132431310424324340131322210123344310324331230),
       (8, 0o423131440114433210232213120143314310133342410431323340443133340),
       (8, 0o121222310133444210333421330443323340143243410312443430134233110),
       (8, 0o313444430214344120221423120444344240113431410334444130144233310),
       (8, 0o143433310212232420413333140314442130334323130243334320132344410),
       (8, 0o123414310243443220124213410311443230134144110244421320433144440)])
    (CycleCode.dead_cons dead483 <|
      CycleCode.dead_cons dead574 <|
      CycleCode.dead_cons dead617 <|
      CycleCode.dead_cons dead643 <|
      CycleCode.dead_cons dead803 <|
      CycleCode.dead_cons dead819 <|
      CycleCode.dead_cons dead931 <|
      CycleCode.dead_cons dead974 <|
      CycleCode.dead_cons dead982 <|
      CycleCode.dead_cons dead983 <|
      CycleCode.dead_cons dead985 <|
      CycleCode.dead_cons dead988 <|
      CycleCode.dead_cons dead1248 <|
      CycleCode.dead_cons dead1269 <|
      CycleCode.dead_cons dead1492 <|
      CycleCode.dead_cons dead1519 <|
      CycleCode.dead_cons dead1522 <|
      CycleCode.dead_cons dead1588 <|
      CycleCode.dead_cons dead1719 <|
      CycleCode.dead_cons dead1734 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1919 <|
      CycleCode.dead_cons dead1939 <|
      CycleCode.dead_cons dead2034 <|
      CycleCode.dead_cons dead2063 <|
      CycleCode.dead_cons dead2188 <|
      CycleCode.dead_cons dead2208 <|
      CycleCode.dead_cons dead2210 <|
      CycleCode.dead_cons dead2211 <|
      CycleCode.dead_cons dead2215 <|
      CycleCode.dead_cons dead2220 <|
      CycleCode.dead_cons dead2223 <|
      CycleCode.dead_cons dead2225 <|
      CycleCode.dead_cons dead2226 <|
      CycleCode.dead_cons dead2241 <|
      CycleCode.dead_cons dead2256 <|
      CycleCode.dead_cons dead2258 <|
      CycleCode.dead_cons dead2267 <|
      CycleCode.dead_cons dead2271 <|
      CycleCode.dead_cons dead2342 <|
      CycleCode.dead_cons dead2395 <|
      CycleCode.dead_cons dead2399 <|
      CycleCode.dead_cons dead2408 <|
      CycleCode.dead_cons dead2414 <|
      CycleCode.dead_cons dead2429 <|
      CycleCode.dead_cons dead2434 <|
      CycleCode.dead_cons dead2435 <|
      CycleCode.dead_cons dead2473 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2501 <|
      CycleCode.dead_cons dead2508 <|
      CycleCode.dead_cons dead2510 <|
      CycleCode.dead_cons dead2519 <|
      CycleCode.dead_cons dead2542 <|
      CycleCode.dead_cons dead2543 <|
      CycleCode.dead_cons dead2557 <|
      CycleCode.dead_cons dead2558 <|
      CycleCode.dead_cons dead2560 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2577 <|
      CycleCode.dead_cons dead2578 <|
      CycleCode.dead_cons dead2582 <|
      CycleCode.dead_cons dead2586 <|
      CycleCode.dead_cons dead2587 <|
      CycleCode.dead_cons dead2589 <|
      CycleCode.dead_cons dead2590 <|
      CycleCode.dead_cons dead2591 <|
      CycleCode.dead_cons dead2593 <|
      CycleCode.dead_cons dead2594 <|
      CycleCode.dead_cons dead2598 <|
      CycleCode.dead_cons dead2599 <|
      CycleCode.dead_cons dead2600 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
