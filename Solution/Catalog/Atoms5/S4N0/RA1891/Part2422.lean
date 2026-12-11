/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part223
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part517
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part652
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part683
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part711
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part895
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part991
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1087
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1114
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1179
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1193
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1379
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1399
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1418
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1541
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1839
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1840
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1843
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1872
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1922
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1930
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1935
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1937
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1960
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1982
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1989
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2223
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2224
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2247
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2274
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2289
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2290
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2296
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2325
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2334
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2367
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2372
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2379
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2390
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2400
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2408
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2410
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2411
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2412
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2413
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2414
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2415
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2422
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2422. -/
def lemmas2422 : List CycleCode.ChunkLemma :=
  [⟨8, 0o143313410144321410131333410141334310324131430343231230141334410, 0, 1, 3, 2,
    [0x00341328076, 0x10536804572, 0x21024013578, 0x30124370186], [0, 1, 0, 2, 3]⟩,
   ⟨8, 0o413433140433342140144143310424343440133334210423414340112433210, 0, 1, 3, 2,
    [0x41312708365, 0x50025073168, 0x61421780365, 0x70323678451, 0x81221473805, 0x90787364215,
    0xa1423780156, 0xb1021350768, 0xc0157142083, 0xd0237021856, 0xe0436287415, 0xf0171502386,
    0x101535817062, 0x110023571068, 0x120020154738, 0x131431486275, 0x140170415283,
    0x151330618752, 0x161246312857, 0x170618730256, 0x181263214875, 0x190342138750,
    0x1a1462183475, 0x1b1241263857], [0, 1, 2, 3, 4, 4, 0, 1, 2, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13,
    6, 7, 14, 9, 15, 12, 6, 16, 17, 18, 19, 20, 21, 21, 17, 22, 19, 23, 17]⟩,
   ⟨8, 0o331412230143433310344131430433143440344144330132313410123314310, 0, 1, 3, 4,
    [0x1c0525867403, 0x1d1100001486, 0x1e1786534702, 0x1f0356378204, 0x201256423870,
    0x211031405628, 0x220572856340, 0x231065013428, 0x240100423681], [0, 1, 2, 3, 1, 1, 4, 1, 5,
    6, 1, 7, 8, 1, 1]⟩,
   ⟨8, 0o443142340344123430311243430242114120224411420442222240233414420, 0, 1, 3, 3,
    [0x250175260481, 0x260514860752, 0x1d1400086540], [0, 1, 2]⟩,
   ⟨8, 0o431234440141331310434331440334321330142334310444334440141332410, 0, 1, 3, 2,
    [0x271527845301, 0x1d1400084260, 0x281332458701, 0x291062134758, 0x2a0226547810,
    0x2b1557842610, 0x2c0447582603, 0x2d0147502681, 0x2e0176302485, 0x2f0154706281,
    0x301025746308], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩,
   ⟨8, 0o143433210443234440131313410324343330144321210223334420124134210, 0, 1, 3, 3,
    [0x311063510748, 0x321245376810, 0x241100314680, 0x331016405738, 0x341156407183], [0, 1, 2, 3,
    4, 2, 0, 1, 2, 2, 1]⟩,
   ⟨8, 0o144333410144313410233434420331334330411333340443141140343331430, 0, 1, 4, 1,
    [0x351425186730, 0x360618652703, 0x370326738054, 0x380051670328, 0x1d1200056830,
    0x391321738056, 0x3a0330678254, 0x3b0573802654, 0x3c0036740528, 0x3d0300038265,
    0x3e1203576824, 0x3f0170354682, 0x400406287345, 0x410302318745, 0x421130547682,
    0x430110567382, 0x441305368742, 0x450003571628], [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 9, 10, 11,
    12, 13, 14, 15, 16, 17]⟩]

/-- The networks of the lemmas of part 2422 are well formed and occur in no representation. -/
theorem dead2422 : ∀ p ∈ lemmas2422.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas223.map (fun l => (l.n, l.code)),
       lemmas517.map (fun l => (l.n, l.code)),
       lemmas652.map (fun l => (l.n, l.code)),
       lemmas683.map (fun l => (l.n, l.code)),
       lemmas711.map (fun l => (l.n, l.code)),
       lemmas895.map (fun l => (l.n, l.code)),
       lemmas991.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1087.map (fun l => (l.n, l.code)),
       lemmas1114.map (fun l => (l.n, l.code)),
       lemmas1179.map (fun l => (l.n, l.code)),
       lemmas1193.map (fun l => (l.n, l.code)),
       lemmas1379.map (fun l => (l.n, l.code)),
       lemmas1399.map (fun l => (l.n, l.code)),
       lemmas1418.map (fun l => (l.n, l.code)),
       lemmas1541.map (fun l => (l.n, l.code)),
       lemmas1576.map (fun l => (l.n, l.code)),
       lemmas1839.map (fun l => (l.n, l.code)),
       lemmas1840.map (fun l => (l.n, l.code)),
       lemmas1843.map (fun l => (l.n, l.code)),
       lemmas1872.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1922.map (fun l => (l.n, l.code)),
       lemmas1930.map (fun l => (l.n, l.code)),
       lemmas1935.map (fun l => (l.n, l.code)),
       lemmas1937.map (fun l => (l.n, l.code)),
       lemmas1960.map (fun l => (l.n, l.code)),
       lemmas1982.map (fun l => (l.n, l.code)),
       lemmas1989.map (fun l => (l.n, l.code)),
       lemmas2223.map (fun l => (l.n, l.code)),
       lemmas2224.map (fun l => (l.n, l.code)),
       lemmas2247.map (fun l => (l.n, l.code)),
       lemmas2274.map (fun l => (l.n, l.code)),
       lemmas2289.map (fun l => (l.n, l.code)),
       lemmas2290.map (fun l => (l.n, l.code)),
       lemmas2296.map (fun l => (l.n, l.code)),
       lemmas2325.map (fun l => (l.n, l.code)),
       lemmas2334.map (fun l => (l.n, l.code)),
       lemmas2367.map (fun l => (l.n, l.code)),
       lemmas2372.map (fun l => (l.n, l.code)),
       lemmas2379.map (fun l => (l.n, l.code)),
       lemmas2390.map (fun l => (l.n, l.code)),
       lemmas2400.map (fun l => (l.n, l.code)),
       lemmas2408.map (fun l => (l.n, l.code)),
       lemmas2410.map (fun l => (l.n, l.code)),
       lemmas2411.map (fun l => (l.n, l.code)),
       lemmas2412.map (fun l => (l.n, l.code)),
       lemmas2413.map (fun l => (l.n, l.code)),
       lemmas2414.map (fun l => (l.n, l.code)),
       lemmas2415.map (fun l => (l.n, l.code))])
    (refs :=
      [(36, 2), (16, 16), (17, 19), (49, 10), (33, 30), (25, 9), (25, 10), (47, 30), (1, 8),
       (47, 31), (33, 31), (25, 11), (1, 10), (34, 0), (46, 4), (28, 17), (5, 6), (28, 18),
       (1, 11), (48, 0), (1, 12), (48, 2), (23, 30), (34, 1), (44, 25), (1, 9), (23, 24),
       (44, 24), (37, 8), (21, 5), (24, 16), (43, 13), (48, 20), (2, 11), (40, 3), (6, 23),
       (35, 0), (15, 4), (46, 9), (19, 5), (4, 21), (47, 6), (8, 3), (0, 2), (41, 24), (26, 31),
       (18, 16), (12, 24), (39, 20), (48, 24), (42, 4), (22, 5), (3, 13), (11, 21), (11, 22),
       (30, 20), (49, 17), (29, 25), (31, 19), (14, 26), (32, 14), (7, 16), (38, 28), (32, 13),
       (10, 0), (20, 1), (45, 17), (27, 7), (9, 28), (13, 28)])
    (imports :=
      [(8, 0o114433410232132120314344330341342130312314430413331140142432110),
       (8, 0o414133340214113120341334130334414430134311310413134340133344110),
       (8, 0o334411430411143340134344110244241320443114440311434430143423110),
       (8, 0o431433340133144310342441330433143440131312310223443320234411220),
       (8, 0o341243130421143440113311210442321140213413420433432140313133330),
       (8, 0o423143140414144240131233110434214340332411330423424340114322210),
       (8, 0o341214330421431440113311210422321140423143240434332240331133330),
       (8, 0o133124410342443330423443440231312220142243310144441410143432410),
       (8, 0o324112330344211230432414440321114330243122220412141440331113130),
       (8, 0o222212420443331240341342430334423430241131320442334440141441410),
       (8, 0o142233410314434430114132110423124140132344210133313310344312330),
       (8, 0o313244230411432140343413130313321430124443110324343230122134210),
       (8, 0o111444410333134130441231340231443420221411320334321230144341310),
       (8, 0o431314340133114310213421320424333140214113220424144140434234240),
       (8, 0o311443430324344130232441220212444320331432130413442340144441110),
       (8, 0o311342430114324110444141140233234420123434310132213210144423310),
       (8, 0o314344130111333110244124120413331440134434110224313320413234240),
       (8, 0o143423210443331440114413410314243130142234110233344420221122320),
       (8, 0o244231220143133410143324410114423410342313130431334440123242310),
       (8, 0o431413340323341330242411220222343420433132240433442340131133310),
       (8, 0o133133410314233330412443140142314110444322440213342420143434110),
       (8, 0o444233140214132420313344130241324120132313410143331310312432430),
       (8, 0o433211440434133340412333340321424130234112220321331330143344210),
       (8, 0o233141420123242310413143240314313130242423120431414440442432340),
       (8, 0o443423340143233410322433430324143230141222210233344420133311310),
       (8, 0o244231320412342440323114130244322220213333420111414110432133140),
       (8, 0o431443340321243330243411220222341420333423230413442340133133110),
       (8, 0o324321430334214230412344340423334140233222220321133330144433210),
       (8, 0o414133340213334120121314110343313230124331410143333210434134440),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o121124210143443210344431430333413430114244310214443120423344140),
       (8, 0o143143310334434430413443340112114110233443120333342330134413310),
       (8, 0o143324410334344430434113340421434340133234210144411310244143420),
       (8, 0o333344130411413340143443110444431440133443410334144330213443320),
       (8, 0o113341210244333120143333410143334410343433430441333440123333410),
       (8, 0o144433310413433440131444110341343330344341430443341440233434420),
       (6, 0o344130030344100430314004430130014110400314340),
       (8, 0o444331240134312410144344310341234430132334410121131310322422230),
       (8, 0o232222420141334310131332410343121330344231430442333440144314410),
       (8, 0o414313340314233130112424110344334130444122440233344420133234310),
       (8, 0o144222310431433440321434330144421210142241410332344430133342310),
       (8, 0o441331240314431430333421130424234340132343210431344340121222310),
       (8, 0o343314430144131410432333440124334310144112210234334420141334310),
       (8, 0o423314440114333210212243120433434140433132340414323340143443110),
       (8, 0o141343310343442430141331410433133440341441330113433410232311120),
       (8, 0o143344410343414430341133430413133440344441130334113430244314320),
       (8, 0o424314340113431210213134120433333140344143330444313440131334410),
       (8, 0o433142340134344310443143340143114410333433430442413340234413420),
       (8, 0o344413330431441440132334310344141330114142410223434120431314240),
       (8, 0o434313340433344340413124340143433110244133420413413440134244110),
       (8, 0o144313410433341440343334330124233410143133210443434440141323410),
       (8, 0o431443440333143330414411340123443110342414230313443430143142110),
       (8, 0o311342430331434130443141340214331420423443140432314240144433310),
       (8, 0o431443340311344330114141110312341130134434110433412340134434310),
       (8, 0o114433110411342140131344110343341330344331430433433440112434310),
       (8, 0o334143330144314310314444430213314120433434140333143330234433320),
       (8, 0o414333340133141110134344310433333340144314310423433440131434210),
       (8, 0o343134430411431440413313140414311140334343130444334340141134410),
       (8, 0o143343310344433430133143410234434320144443310333314430233444320),
       (8, 0o314314430414433140413134140433334140333143330144313310243333420),
       (8, 0o433134440143133310444333440323313430344314230314333430143334110),
       (6, 0o144330010444300440133004410330034330100333310),
       (8, 0o143433410443334440311423430114343110443331140133344410444233340),
       (8, 0o434413340133344310334444330211343320443134140333441430134433310),
       (8, 0o344413330331441430134334310144441310344144430333434430231344320),
       (8, 0o413443340441333140143333410131441410344433330443331440233344420),
       (8, 0o144433310443433440231144420334443330114341310443314140233444420),
       (8, 0o341311430334144430143131310143334410333113430441413340244333420),
       (8, 0o414334340414324140334434130413434340142334110344243430434342440),
       (8, 0o134334410331444330441334340313331430141341110334433430244331320)])
    (CycleCode.dead_cons dead223 <|
      CycleCode.dead_cons dead517 <|
      CycleCode.dead_cons dead652 <|
      CycleCode.dead_cons dead683 <|
      CycleCode.dead_cons dead711 <|
      CycleCode.dead_cons dead895 <|
      CycleCode.dead_cons dead991 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1087 <|
      CycleCode.dead_cons dead1114 <|
      CycleCode.dead_cons dead1179 <|
      CycleCode.dead_cons dead1193 <|
      CycleCode.dead_cons dead1379 <|
      CycleCode.dead_cons dead1399 <|
      CycleCode.dead_cons dead1418 <|
      CycleCode.dead_cons dead1541 <|
      CycleCode.dead_cons dead1576 <|
      CycleCode.dead_cons dead1839 <|
      CycleCode.dead_cons dead1840 <|
      CycleCode.dead_cons dead1843 <|
      CycleCode.dead_cons dead1872 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1922 <|
      CycleCode.dead_cons dead1930 <|
      CycleCode.dead_cons dead1935 <|
      CycleCode.dead_cons dead1937 <|
      CycleCode.dead_cons dead1960 <|
      CycleCode.dead_cons dead1982 <|
      CycleCode.dead_cons dead1989 <|
      CycleCode.dead_cons dead2223 <|
      CycleCode.dead_cons dead2224 <|
      CycleCode.dead_cons dead2247 <|
      CycleCode.dead_cons dead2274 <|
      CycleCode.dead_cons dead2289 <|
      CycleCode.dead_cons dead2290 <|
      CycleCode.dead_cons dead2296 <|
      CycleCode.dead_cons dead2325 <|
      CycleCode.dead_cons dead2334 <|
      CycleCode.dead_cons dead2367 <|
      CycleCode.dead_cons dead2372 <|
      CycleCode.dead_cons dead2379 <|
      CycleCode.dead_cons dead2390 <|
      CycleCode.dead_cons dead2400 <|
      CycleCode.dead_cons dead2408 <|
      CycleCode.dead_cons dead2410 <|
      CycleCode.dead_cons dead2411 <|
      CycleCode.dead_cons dead2412 <|
      CycleCode.dead_cons dead2413 <|
      CycleCode.dead_cons dead2414 <|
      CycleCode.dead_cons dead2415 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
