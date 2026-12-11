/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part358
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part398
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part469
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part568
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part637
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part671
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part780
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part866
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part901
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part914
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part992
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1093
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1118
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1141
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1156
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1165
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1166
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1167
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1256
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1263
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1297
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1353
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1376
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1397
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1483
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1517
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1628
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1752
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1839
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1894
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1941
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1997
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2037
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2057
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2073
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2116
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2141
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2179
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2218
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2257
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2296
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2315
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2317
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2319
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2332
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2334
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2335
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2352
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2352. -/
def lemmas2352 : List CycleCode.ChunkLemma :=
  [⟨8, 0o331144330211144320443141140343311430342413430334413430134432310, 0, 1, 4, 3,
    [0x01200617840, 0x10406185274, 0x20006734128, 0x31427085146, 0x40103471682, 0x50510835746],
    [0, 0, 1, 2, 0, 0, 3, 1, 4, 4, 5]⟩,
   ⟨8, 0o123114410443434240141423410334313430414141340324344130144234210, 0, 1, 3, 3,
    [0x61400786401, 0x71551840273, 0x81618045726, 0x91400082431, 0xa1300458231, 0xb0401485237,
    0xc1784723610, 0xd1638415076, 0xe0781023467], [0, 1, 2, 3, 3, 4, 0, 5, 2, 0, 6, 0, 7, 8]⟩,
   ⟨8, 0o434342140133324310343144330421433440133433210112211310414443140, 0, 1, 3, 1,
    [0xf1205673824, 0x100500832675, 0x91400087365, 0x110057061438, 0x120254263870, 0x90200065870,
    0xa1400782356, 0x130783462570, 0x141565870324, 0x151563850724, 0x161557830624, 0x170165123087,
    0x181301568724, 0x190432681570, 0x1a0156120783, 0x1b1638642507, 0x60400283765, 0x1c1502813756,
    0x1d0331658702, 0x1e1785610732, 0x1f1365038742], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 2, 10, 11, 12,
    13, 14, 15, 16, 17, 12, 18, 19, 20]⟩,
   ⟨8, 0o143324210413431440431343140133233310143241310434333440121423310, 0, 1, 4, 2,
    [0x201786501723, 0x211781607532, 0x90300058260, 0x220432487610, 0x230256071832], [0, 1, 2, 2,
    3, 4]⟩,
   ⟨8, 0o341314130414313440131341110224434320341131230444134440113441410, 0, 1, 3, 3,
    [0x241120641583, 0x250252436801, 0x260045021638, 0x270562815403, 0x281060142538,
    0x290426185430, 0x2a0781526403, 0x2b1225164830, 0x2c0152016483, 0x2d0256423810,
    0x2e1782654103, 0x2f0786124503, 0x300341658203, 0x310015206438, 0x320131520684,
    0x331781425630, 0x341131046285, 0x351445681230, 0x361251246803, 0x370362148530], [0, 1, 2, 3,
    4, 5, 6, 7, 8, 9, 9, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 14, 15, 15, 15, 16, 16, 16, 17,
    17, 18, 18, 18, 19, 19]⟩,
   ⟨8, 0o431143440112142310413411140333412130243413320413443440442143140, 0, 1, 3, 3,
    [0x380214237805, 0x90200047850, 0x391618457302, 0x90200074820], [0, 1, 2, 1, 3]⟩,
   ⟨8, 0o214344120143443110133444410122433310431443240314442330113441110, 0, 1, 2, 3,
    [0x3a0003215468, 0x3b1573865201, 0x3c0053472108, 0x3d0273652801, 0x3e1628046513,
    0x3f1356438120], [0, 0, 1, 2, 3, 4, 4, 1, 3, 5]⟩]

/-- The networks of the lemmas of part 2352 are well formed and occur in no representation. -/
theorem dead2352 : ∀ p ∈ lemmas2352.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas358.map (fun l => (l.n, l.code)),
       lemmas398.map (fun l => (l.n, l.code)),
       lemmas469.map (fun l => (l.n, l.code)),
       lemmas568.map (fun l => (l.n, l.code)),
       lemmas637.map (fun l => (l.n, l.code)),
       lemmas671.map (fun l => (l.n, l.code)),
       lemmas780.map (fun l => (l.n, l.code)),
       lemmas866.map (fun l => (l.n, l.code)),
       lemmas901.map (fun l => (l.n, l.code)),
       lemmas914.map (fun l => (l.n, l.code)),
       lemmas992.map (fun l => (l.n, l.code)),
       lemmas1093.map (fun l => (l.n, l.code)),
       lemmas1118.map (fun l => (l.n, l.code)),
       lemmas1141.map (fun l => (l.n, l.code)),
       lemmas1156.map (fun l => (l.n, l.code)),
       lemmas1165.map (fun l => (l.n, l.code)),
       lemmas1166.map (fun l => (l.n, l.code)),
       lemmas1167.map (fun l => (l.n, l.code)),
       lemmas1256.map (fun l => (l.n, l.code)),
       lemmas1263.map (fun l => (l.n, l.code)),
       lemmas1297.map (fun l => (l.n, l.code)),
       lemmas1353.map (fun l => (l.n, l.code)),
       lemmas1376.map (fun l => (l.n, l.code)),
       lemmas1397.map (fun l => (l.n, l.code)),
       lemmas1483.map (fun l => (l.n, l.code)),
       lemmas1517.map (fun l => (l.n, l.code)),
       lemmas1628.map (fun l => (l.n, l.code)),
       lemmas1752.map (fun l => (l.n, l.code)),
       lemmas1839.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1894.map (fun l => (l.n, l.code)),
       lemmas1941.map (fun l => (l.n, l.code)),
       lemmas1997.map (fun l => (l.n, l.code)),
       lemmas2037.map (fun l => (l.n, l.code)),
       lemmas2057.map (fun l => (l.n, l.code)),
       lemmas2073.map (fun l => (l.n, l.code)),
       lemmas2116.map (fun l => (l.n, l.code)),
       lemmas2141.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2179.map (fun l => (l.n, l.code)),
       lemmas2218.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2257.map (fun l => (l.n, l.code)),
       lemmas2296.map (fun l => (l.n, l.code)),
       lemmas2315.map (fun l => (l.n, l.code)),
       lemmas2317.map (fun l => (l.n, l.code)),
       lemmas2319.map (fun l => (l.n, l.code)),
       lemmas2332.map (fun l => (l.n, l.code)),
       lemmas2334.map (fun l => (l.n, l.code)),
       lemmas2335.map (fun l => (l.n, l.code))])
    (refs :=
      [(43, 0), (20, 29), (26, 13), (6, 31), (14, 10), (47, 22), (41, 22), (8, 21), (48, 24),
       (29, 5), (38, 0), (5, 15), (32, 8), (23, 0), (30, 10), (42, 27), (36, 1), (40, 29),
       (10, 27), (4, 19), (34, 14), (34, 15), (18, 15), (35, 19), (9, 4), (18, 16), (46, 24),
       (2, 10), (0, 10), (18, 17), (39, 6), (37, 28), (44, 12), (44, 14), (7, 28), (48, 28),
       (16, 18), (3, 10), (24, 1), (3, 11), (3, 15), (3, 14), (3, 12), (3, 16), (11, 10),
       (22, 11), (28, 20), (15, 1), (17, 28), (13, 18), (21, 29), (12, 10), (45, 5), (3, 13),
       (16, 23), (1, 3), (27, 3), (48, 29), (19, 18), (49, 0), (25, 2), (47, 27), (31, 8),
       (33, 10)])
    (imports :=
      [(6, 0o344130030344100430314004430130014110400314340),
       (8, 0o414433340432131140313434330114442110334313130443344340131344410),
       (8, 0o432313440311413330114442110343131130344144430333143430143414310),
       (8, 0o341443130414314440331431130143444310132431410433143340114342310),
       (8, 0o233144320314143330131443110431414340433411340314441330133443110),
       (8, 0o134143410424334340434434240413114340342434130133343410144312310),
       (6, 0o414330040114400110334004130430034340100344310),
       (8, 0o341212330431431440141411310444421440233141420132344310131143310),
       (8, 0o413334440434411140423233340144334210213343420114124110341333130),
       (5, 0o114400010434000140430004340100044310),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o133224410434314340113333310314324130142233110414134440144332110),
       (8, 0o142134410444334440111332410334214130413331340434334140144323310),
       (8, 0o341331430144413410314431430313434130223344120331143230143343310),
       (8, 0o332414330131434310243442320434141440331143330434344340134411310),
       (8, 0o331441330143444310341441430413343440113441110231443120234433320),
       (7, 0o331414030121230310133401210343041330410123440304343130),
       (8, 0o341134430142431410444331440233112420131344310434333340141311310),
       (8, 0o331443430234344320313411330314444130133433110333444330144143310),
       (8, 0o134343310431433340323444330314431230341443130343344430133441410),
       (8, 0o113344410443344140141333410143333410413431440134433110244333320),
       (8, 0o411334440134413110442331340344434430113342410334134130243343320),
       (8, 0o443314440141333410143333410441331440313133430444331140243333420),
       (8, 0o123344410134433210134123310114434310313444130314314130243243120),
       (8, 0o333411330121211310134443210134441310133124310331144330231443320),
       (8, 0o131343310341341330121441410143331210124431410343443230131434410),
       (8, 0o113434410234433120142133310144144410133342410134314310143313310),
       (8, 0o143134410433344440441333340243313420413331440344433130144333410),
       (8, 0o143413310311344430114333110421241140434134240433431340134324310),
       (8, 0o334233130211241320114434110434321140334324330143444310111334410),
       (8, 0o341412330113434410233441120324143330141143210432344440134411310),
       (8, 0o134434410333444330441314340243143420433341440334433330244113320),
       (8, 0o443211340314134430343143130124424410333113230241314320134443410),
       (8, 0o243343120413433440113433110234433120342443330413344440113342110),
       (8, 0o114334310342443130131324410132432310142341310314432430133242110),
       (8, 0o444333140113334410214334120443233140244334420443333440114324410),
       (8, 0o342311430431341440113232310311231130443133140341421430141323410),
       (8, 0o113444310233144120213443320411443140131413110334441330134441310),
       (8, 0o142412310413434440413132140433143140143143310422313440134313210),
       (8, 0o311413430141243110344311430341441430143124410423431440143143210),
       (8, 0o411433240133314110334341330212343320141334110433132440124431310),
       (8, 0o341123430124143410334411230414314340134214110243444320143134410),
       (8, 0o341143430341414430141431410324311430134441210423144340144334210),
       (8, 0o134214310431343340134314310123421310323134230344433230133143410),
       (8, 0o143414310443233440134313410143443310124124410124333210133144210),
       (8, 0o411313440134113110223441320334434230141113310333144430143441310),
       (8, 0o421444140412334240311431130143442110332431430134343310114342310),
       (8, 0o433313140131434310443143340214331420142143110433314440114432310),
       (8, 0o411324240133414110413341340414333140331243130434134340124431310),
       (8, 0o341144330144134410432331440341314330142412410234331420134332310),
       (8, 0o433144240341134330144413410433211440334414330214343320124124110),
       (8, 0o433111440334131330211233320144314110343111430341324430141333410),
       (8, 0o312341430131344110343432330123131410433433240311443330144313110),
       (8, 0o113322310334143130114343310431434140331214330432431340133441310),
       (8, 0o411313440331413130243341320133231410143143310433133440143423310),
       (8, 0o311144330424134140433411240412414340443413140344342430134143410),
       (8, 0o344334430331144430241134320113131410443311140334413430144313310),
       (8, 0o443433340343141430314343430411443140133314110423431340131443210),
       (8, 0o111443210433131140332411330424343340114412210423344140121134210),
       (8, 0o412131340344314130131242410134314310433331340141124310134433410),
       (8, 0o311344430134314110422411340441334240311432430134141110244131320),
       (8, 0o321441430334413230141341310344444430113441410231134120143443310),
       (8, 0o112344310214343120343112130312134430134433110344412330433114440),
       (8, 0o114334310341334130122234410143131210432332440414323340134312110)])
    (CycleCode.dead_cons dead358 <|
      CycleCode.dead_cons dead398 <|
      CycleCode.dead_cons dead469 <|
      CycleCode.dead_cons dead568 <|
      CycleCode.dead_cons dead637 <|
      CycleCode.dead_cons dead671 <|
      CycleCode.dead_cons dead780 <|
      CycleCode.dead_cons dead866 <|
      CycleCode.dead_cons dead901 <|
      CycleCode.dead_cons dead914 <|
      CycleCode.dead_cons dead992 <|
      CycleCode.dead_cons dead1093 <|
      CycleCode.dead_cons dead1118 <|
      CycleCode.dead_cons dead1141 <|
      CycleCode.dead_cons dead1156 <|
      CycleCode.dead_cons dead1165 <|
      CycleCode.dead_cons dead1166 <|
      CycleCode.dead_cons dead1167 <|
      CycleCode.dead_cons dead1256 <|
      CycleCode.dead_cons dead1263 <|
      CycleCode.dead_cons dead1297 <|
      CycleCode.dead_cons dead1353 <|
      CycleCode.dead_cons dead1376 <|
      CycleCode.dead_cons dead1397 <|
      CycleCode.dead_cons dead1483 <|
      CycleCode.dead_cons dead1517 <|
      CycleCode.dead_cons dead1628 <|
      CycleCode.dead_cons dead1752 <|
      CycleCode.dead_cons dead1839 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1894 <|
      CycleCode.dead_cons dead1941 <|
      CycleCode.dead_cons dead1997 <|
      CycleCode.dead_cons dead2037 <|
      CycleCode.dead_cons dead2057 <|
      CycleCode.dead_cons dead2073 <|
      CycleCode.dead_cons dead2116 <|
      CycleCode.dead_cons dead2141 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2179 <|
      CycleCode.dead_cons dead2218 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2257 <|
      CycleCode.dead_cons dead2296 <|
      CycleCode.dead_cons dead2315 <|
      CycleCode.dead_cons dead2317 <|
      CycleCode.dead_cons dead2319 <|
      CycleCode.dead_cons dead2332 <|
      CycleCode.dead_cons dead2334 <|
      CycleCode.dead_cons dead2335 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
