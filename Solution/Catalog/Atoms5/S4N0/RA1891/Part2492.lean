/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part530
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part557
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part586
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part634
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part711
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part993
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part995
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part996
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1157
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1194
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1202
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1216
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1271
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1469
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1480
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1488
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1491
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1493
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1529
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1561
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1589
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1655
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1669
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1787
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1825
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1963
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2000
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2034
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2199
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2270
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2296
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2318
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2338
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2362
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2386
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2424
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2428
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2442
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2473
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2490
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2492
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2492. -/
def lemmas2492 : List CycleCode.ChunkLemma :=
  [⟨8, 0o113334410411341140341343130444431440133331410314434330141443110, 0, 1, 3, 4,
    [0x00500850137, 0x11110375684, 0x20200075810, 0x30235704816, 0x41200573810, 0x50446385701,
    0x20100020584, 0x61247350861], [0, 1, 2, 2, 3, 4, 5, 6, 6, 2, 7, 0, 1]⟩,
   ⟨8, 0o431333440121343310442141240212131420443332140143412410443413440, 0, 1, 3, 3,
    [0x71553812607, 0x81324078156, 0x00000276308, 0x90678356012, 0xa0780743621, 0xb1015062378,
    0x20200036821], [0, 1, 2, 3, 4, 5, 6, 6]⟩,
   ⟨8, 0o132212110243413320134232410133423310434144340432123340313344330, 0, 1, 4, 4,
    [0xc1415286034, 0x21200034861, 0xd0520834516, 0x01000624308, 0xe0046150328, 0xa1780273461],
    [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o242134320414343440434332140331314330124334310344431230133334410, 0, 1, 4, 4,
    [0xf0100512680, 0x00000620158], [0, 0, 1, 1]⟩,
   ⟨8, 0o311414330313414130223141120434243240334143330434114340134424310, 0, 1, 3, 3,
    [0x21400082310, 0x100016705238, 0x110502837015, 0x00000362708, 0x41000276438, 0x121786573201],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 3]⟩,
   ⟨8, 0o342143230313312430122122110343413230443432440313113430122243110, 0, 1, 4, 4,
    [0x131216427830, 0x00300218430], [0, 1]⟩,
   ⟨8, 0o311342130134434110443331340314434430333443130422334340114343210, 0, 1, 3, 4,
    [0x01400680145, 0x140534851067, 0x150648065213, 0x161435480176, 0x170648103265, 0x40200654801,
    0x21300058610, 0x181256341820, 0x41100650783, 0x190532814065, 0x1a1463580124, 0x1b0114650283],
    [0, 1, 2, 2, 3, 4, 5, 0, 6, 5, 7, 8, 9, 0, 1, 10, 11, 11, 6]⟩,
   ⟨8, 0o341344130324343430142121210222234420134432210344412330113224410, 0, 1, 3, 3,
    [0x21400086210, 0x1c0787462310, 0x1d1272130846, 0x1e1781032764, 0x1f0521837046, 0x00000672318,
    0x200307158632], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 1, 5, 6, 5]⟩,
   ⟨8, 0o414323340324413130141224210124334410344241230133124410133234310, 0, 1, 4, 3,
    [0x41200437801, 0x00500841073, 0x21100010687, 0x20300038410], [0, 1, 2, 1, 3, 0, 2, 3]⟩,
   ⟨8, 0o243413320222212420313443230124142110133123210433144340132413310, 0, 1, 4, 3,
    [0x21200072810, 0xf1200512830, 0x40200275810, 0x01500820157, 0x20100001485], [0, 0, 0, 0, 1,
    1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 3, 3]⟩,
   ⟨8, 0o433421340433131340132143310412243340244212120221312420331424230, 0, 1, 3, 4,
    [0xf1100567380, 0x210007602358, 0x01000370658, 0x220787613502, 0x230573840651, 0x240638620715,
    0x250437184526, 0x261543876051, 0x271345318760, 0x280274513860, 0x290786315702,
    0x2a1638607125, 0x201307548360, 0x2b1317468502, 0x2c1337658102, 0x2d0470683154,
    0x2e0075140638, 0x2f1435786102, 0x301678631502], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 2, 12,
    13, 14, 0, 3, 15, 16, 10, 2, 17, 18]⟩,
   ⟨8, 0o323141430243413220221223420434413240322441330311124230343242130, 0, 1, 3, 4,
    [0x220786214705, 0x290782417605, 0x230564830271, 0x240648250617, 0x2a1648206157,
    0x2f1447682105, 0x301668241705, 0x310534817605, 0x2c1346278105, 0x2d0460284173,
    0x210006205478, 0x01000460278, 0x261534862071, 0x201306738420, 0x321648736152, 0xf1100726480,
    0x2e0067130248, 0x271337418620, 0x280263714820], [0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 8, 9, 10, 11,
    12, 13, 14, 11, 12, 13, 15, 10, 11, 15, 16, 11, 17, 18, 17, 18]⟩]

/-- The networks of the lemmas of part 2492 are well formed and occur in no representation. -/
theorem dead2492 : ∀ p ∈ lemmas2492.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas530.map (fun l => (l.n, l.code)),
       lemmas557.map (fun l => (l.n, l.code)),
       lemmas586.map (fun l => (l.n, l.code)),
       lemmas634.map (fun l => (l.n, l.code)),
       lemmas711.map (fun l => (l.n, l.code)),
       lemmas993.map (fun l => (l.n, l.code)),
       lemmas995.map (fun l => (l.n, l.code)),
       lemmas996.map (fun l => (l.n, l.code)),
       lemmas1157.map (fun l => (l.n, l.code)),
       lemmas1194.map (fun l => (l.n, l.code)),
       lemmas1202.map (fun l => (l.n, l.code)),
       lemmas1216.map (fun l => (l.n, l.code)),
       lemmas1271.map (fun l => (l.n, l.code)),
       lemmas1469.map (fun l => (l.n, l.code)),
       lemmas1480.map (fun l => (l.n, l.code)),
       lemmas1488.map (fun l => (l.n, l.code)),
       lemmas1491.map (fun l => (l.n, l.code)),
       lemmas1493.map (fun l => (l.n, l.code)),
       lemmas1529.map (fun l => (l.n, l.code)),
       lemmas1561.map (fun l => (l.n, l.code)),
       lemmas1576.map (fun l => (l.n, l.code)),
       lemmas1589.map (fun l => (l.n, l.code)),
       lemmas1655.map (fun l => (l.n, l.code)),
       lemmas1669.map (fun l => (l.n, l.code)),
       lemmas1787.map (fun l => (l.n, l.code)),
       lemmas1825.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1963.map (fun l => (l.n, l.code)),
       lemmas2000.map (fun l => (l.n, l.code)),
       lemmas2034.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2199.map (fun l => (l.n, l.code)),
       lemmas2270.map (fun l => (l.n, l.code)),
       lemmas2296.map (fun l => (l.n, l.code)),
       lemmas2318.map (fun l => (l.n, l.code)),
       lemmas2338.map (fun l => (l.n, l.code)),
       lemmas2362.map (fun l => (l.n, l.code)),
       lemmas2386.map (fun l => (l.n, l.code)),
       lemmas2424.map (fun l => (l.n, l.code)),
       lemmas2428.map (fun l => (l.n, l.code)),
       lemmas2442.map (fun l => (l.n, l.code)),
       lemmas2473.map (fun l => (l.n, l.code)),
       lemmas2490.map (fun l => (l.n, l.code))])
    (refs :=
      [(42, 0), (28, 19), (26, 5), (13, 5), (30, 0), (10, 13), (17, 29), (41, 13), (19, 12),
       (21, 2), (31, 27), (32, 18), (37, 2), (12, 2), (32, 12), (33, 0), (23, 28), (29, 14),
       (34, 28), (5, 2), (24, 17), (25, 5), (18, 17), (4, 28), (38, 13), (16, 15), (35, 3),
       (20, 20), (22, 8), (15, 16), (1, 10), (3, 8), (39, 13), (40, 30), (12, 22), (27, 31),
       (9, 24), (6, 28), (7, 1), (12, 25), (12, 24), (11, 10), (14, 8), (6, 29), (0, 22),
       (12, 23), (2, 21), (8, 2), (36, 31), (7, 0), (7, 2)])
    (imports :=
      [(6, 0o334410030434100340134004310340044330300114430),
       (8, 0o143433310433143440431333340114443310344311130413434440133344110),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o433413140143134310433413440431143340141113310433341440414111340),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o141334410134114410143331310333434430143313310444133440144343410),
       (8, 0o434311340413413340343144130313433430411143140431113140333441330),
       (8, 0o311213430133144110413411340133423110434113340433443340344144330),
       (8, 0o134112410112232310343344130144312410433123440132334310142433310),
       (8, 0o133443310114333310413443140141244110343433430443341440133423410),
       (8, 0o341413330413344440134331110221243320144134210343431430134324410),
       (8, 0o133134410312341330434343140413312340344334130434433440141434310),
       (8, 0o233144420312441330134343110131412310443444340334431430141443310),
       (8, 0o314344430444333140131444410133334310134431310224343320143434210),
       (8, 0o431413340123344310233441220334143330434133340433444340134414310),
       (6, 0o344130030344100430314004430130014110400314340),
       (8, 0o141143310343433430311441430434313140321441330343344230133431410),
       (7, 0o431343040143340310443201440341033430140433410103421410),
       (8, 0o141134410444331440124311410314314230434334140434334340141134310),
       (8, 0o144433110144242410321434430313144230112321110433443140412312340),
       (8, 0o314334330344431130443114440331134430132343310414311340331112130),
       (8, 0o343414330314141430432133140143444310334112430434413340331344330),
       (8, 0o341444330334411430433141340431344340113443310244111120431433440),
       (8, 0o344313430431144440134334310324331330344114230433434440144334310),
       (8, 0o133434410344133330441443440311344430331311130444341340243431420),
       (8, 0o313334430341243130413443440413331140434323140434443340143434310),
       (8, 0o311343430314444130344431130434434440123444310333444230144343310),
       (8, 0o433144340344133330144443410334414430233414320334344330133443310),
       (8, 0o121413310134341210222221320344344230134132410343424330131234410),
       (8, 0o334141430413324340414234140312313130424434140211222220244334120),
       (8, 0o441313240144332410331421430143234310342131430413343440222222120),
       (8, 0o341442330334124430133241310342444330113413410232222120234443320),
       (7, 0o443334040134330410134203310144034310430334440104324310),
       (7, 0o432431040113430310244302120221043420310344230301331130),
       (8, 0o114133210414332140334114130413214340342334130423313440222122220),
       (8, 0o423343140144334210131343410231234320143431310433331440114423310),
       (8, 0o132444310123443310114342210222243120334444230134432310133424310),
       (8, 0o441432340113324410421231140132343210113331310242222120134333410),
       (8, 0o314421230134343110344434330344144430134234410341444330123314410),
       (8, 0o132144210414433340313432130314414130134443110344344330123344410),
       (8, 0o331424330124132310133441210443344340134213410434343340132434310),
       (8, 0o114413210334411130434424340113244310342144130323143430221222220),
       (8, 0o143332410143323410134133410442333340124334410212212220243334120),
       (8, 0o124314210431442240421214340131131210142141310324421430222112220),
       (8, 0o344133230342142430314114430113212110342314130423413440222122220),
       (8, 0o342413330134342410133432310143244310434133440123443310132324210),
       (8, 0o313344130114433110233443120234234320143443310334344430113423310),
       (8, 0o434433240433132340131424310134243310411311340423344140222221220),
       (8, 0o333144230143342310443113440343213430142433410324413430222122220),
       (8, 0o422132240143442210411322440113213110342341130322433430222222220),
       (8, 0o143332410411324440141233110422431440123331210242222220144343410)])
    (CycleCode.dead_cons dead530 <|
      CycleCode.dead_cons dead557 <|
      CycleCode.dead_cons dead586 <|
      CycleCode.dead_cons dead634 <|
      CycleCode.dead_cons dead711 <|
      CycleCode.dead_cons dead993 <|
      CycleCode.dead_cons dead995 <|
      CycleCode.dead_cons dead996 <|
      CycleCode.dead_cons dead1157 <|
      CycleCode.dead_cons dead1194 <|
      CycleCode.dead_cons dead1202 <|
      CycleCode.dead_cons dead1216 <|
      CycleCode.dead_cons dead1271 <|
      CycleCode.dead_cons dead1469 <|
      CycleCode.dead_cons dead1480 <|
      CycleCode.dead_cons dead1488 <|
      CycleCode.dead_cons dead1491 <|
      CycleCode.dead_cons dead1493 <|
      CycleCode.dead_cons dead1529 <|
      CycleCode.dead_cons dead1561 <|
      CycleCode.dead_cons dead1576 <|
      CycleCode.dead_cons dead1589 <|
      CycleCode.dead_cons dead1655 <|
      CycleCode.dead_cons dead1669 <|
      CycleCode.dead_cons dead1787 <|
      CycleCode.dead_cons dead1825 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1963 <|
      CycleCode.dead_cons dead2000 <|
      CycleCode.dead_cons dead2034 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2199 <|
      CycleCode.dead_cons dead2270 <|
      CycleCode.dead_cons dead2296 <|
      CycleCode.dead_cons dead2318 <|
      CycleCode.dead_cons dead2338 <|
      CycleCode.dead_cons dead2362 <|
      CycleCode.dead_cons dead2386 <|
      CycleCode.dead_cons dead2424 <|
      CycleCode.dead_cons dead2428 <|
      CycleCode.dead_cons dead2442 <|
      CycleCode.dead_cons dead2473 <|
      CycleCode.dead_cons dead2490 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
