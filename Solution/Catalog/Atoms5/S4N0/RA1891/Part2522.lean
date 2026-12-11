/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part217
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part633
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part948
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part949
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part950
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part951
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1218
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1246
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1264
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1277
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1281
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1414
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1517
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1673
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1856
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1929
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1966
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1972
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1978
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2001
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2036
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2053
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2054
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2062
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2068
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2077
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2079
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2132
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2137
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2150
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2164
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2190
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2195
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2241
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2248
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2276
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2307
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2326
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2327
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2354
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2356
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2359
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2360
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2374
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2384
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2402
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2403
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2410
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2411
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2417
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2441
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2444
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2457
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2491
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2505
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2506
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2508
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2516
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2519
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2521
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2522
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2522. -/
def lemmas2522 : List CycleCode.ChunkLemma :=
  [⟨8, 0o143423110341443430331423430411341340231241120313441330413231140, 0, 1, 1, 4,
    [0x00658167403, 0x11400085476, 0x20400387104], [0, 1, 2, 2]⟩,
   ⟨8, 0o432311440344112330144312410211234420114114110431131140342124330, 0, 1, 3, 1,
    [0x31783510672, 0x21400783025, 0x41787056132, 0x51303768512, 0x60357168023], [0, 1, 2, 3, 4]⟩,
   ⟨8, 0o141131310133424410134231310232413320134344310211222320134344110, 0, 1, 3, 3,
    [0x71628763054, 0x80784756203], [0, 1]⟩,
   ⟨8, 0o314131430441131140341434430113111410434311140431343340441314340, 0, 1, 3, 3,
    [0x91786405217, 0x01783160742, 0xa1231724806], [0, 1, 2, 2]⟩,
   ⟨8, 0o341411330134431410121231310134444210133141310441324340231343420, 0, 1, 2, 4,
    [0xb0618624307, 0xc0067214038, 0xd1147253086], [0, 1, 2]⟩,
   ⟨8, 0o341213330321142430111431210434421140432111340343444330132342410, 0, 1, 2, 2,
    [0xe0070612548, 0xf0040153728, 0x101461087524, 0x110145276381, 0x121114760285, 0x131054073128,
    0x141136475281, 0x130027046158, 0xe1040315278, 0xf1070126458, 0x100431084257, 0x111172543681,
    0x120117430582, 0x140163742581, 0x150157624381], [0, 1, 2, 0, 3, 2, 0, 2, 4, 5, 6, 7, 4, 8, 9,
    10, 8, 11, 10, 8, 10, 12, 13, 12, 14]⟩,
   ⟨8, 0o424211240411431240143134110214221420343143130311314430421323140, 0, 1, 3, 3,
    [0x160276230815, 0x170032067158, 0x180403685214, 0x191531852064, 0x1a1451384760,
    0x1b0200071864, 0x1c0571835260, 0x1d1145160283, 0x1e0272103865, 0x1f1414587360,
    0x201172035186, 0x11300058120, 0x210783547120], [0, 1, 2, 2, 3, 3, 3, 4, 5, 6, 7, 5, 8, 9, 10,
    11, 12]⟩,
   ⟨8, 0o443314140314432430344123130414334440214144120324314130112234210, 0, 1, 4, 4,
    [0x220451384607, 0x10200031864, 0x230407286451, 0x241260345812, 0x251146170385,
    0x1b1300058164, 0x260234065812, 0x271678430165, 0x161204762815, 0x171067240158,
    0x1e1207126845], [0, 1, 2, 3, 1, 4, 5, 6, 7, 8, 0, 9, 10]⟩,
   ⟨8, 0o112433110413144140412332140123443110343312230123433410114343210, 0, 1, 2, 4,
    [0x280314628053, 0x290472680143, 0x2a0306518473, 0x2b0057640138, 0x2c1406782543,
    0x2d1531854026, 0x171056432108, 0x1e1226145830], [0, 1, 2, 3, 4, 2, 5, 2, 3, 6, 7]⟩,
   ⟨8, 0o341123230314343430214411120344314130114234410313444130323134130, 0, 1, 4, 4,
    [0x2e0525806431, 0x2f1668524031, 0x301265240831, 0x310536817402, 0x11200064820,
    0x321784761302, 0x330216473820, 0x21400281436, 0x341648365012, 0x350263174820, 0x361443681702,
    0x371531867402], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 6, 7, 8, 9, 10, 9, 10, 9, 10, 11, 11]⟩,
   ⟨8, 0o113444110314213130143143110344144430133423410234114320113413310, 0, 1, 2, 4,
    [0x380247320851, 0x391272340851, 0x3a0425480376, 0x3b1235240876, 0x3c1648027315,
    0x3d1372038451, 0x3e0051740328, 0x3f1135704182, 0x400024637058, 0x410013470528,
    0x3f0134075682, 0x420145172083, 0x431140213785, 0x440638640527], [0, 1, 2, 3, 4, 5, 4, 6, 7,
    6, 7, 8, 9, 10, 11, 12, 11, 13, 11]⟩,
   ⟨8, 0o134143310443142340341244430331413430141411310333421430232441320, 0, 1, 3, 2,
    [0xb0658463712, 0x450413486720, 0x460017236548, 0x470678324106, 0x480073026418,
    0x491115436287, 0x4a0441783206], [0, 1, 2, 1, 3, 4, 5, 4, 6, 6]⟩,
   ⟨8, 0o431343440424133340411431240212134120314411130433342140143314310, 0, 1, 4, 4,
    [0x10400087210, 0x4b1787632510, 0x4c1783726501, 0x4d0032751068, 0x4e1628760154,
    0x1b0400087510, 0x4f1045617038, 0x501063471058, 0x510574810235], [0, 0, 1, 2, 3, 4, 5, 3, 5,
    6, 5, 3, 5, 7, 8, 8]⟩,
   ⟨8, 0o311423430434143140313341330324444130213213220213434120143443110, 0, 1, 3, 3,
    [0x4d1037651048, 0x521678460152, 0x1b1400086510, 0x4f0025416038, 0x11400086710], [0, 1, 2, 0,
    2, 3, 4, 4]⟩]

/-- The networks of the lemmas of part 2522 are well formed and occur in no representation. -/
theorem dead2522 : ∀ p ∈ lemmas2522.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas217.map (fun l => (l.n, l.code)),
       lemmas633.map (fun l => (l.n, l.code)),
       lemmas948.map (fun l => (l.n, l.code)),
       lemmas949.map (fun l => (l.n, l.code)),
       lemmas950.map (fun l => (l.n, l.code)),
       lemmas951.map (fun l => (l.n, l.code)),
       lemmas1218.map (fun l => (l.n, l.code)),
       lemmas1246.map (fun l => (l.n, l.code)),
       lemmas1264.map (fun l => (l.n, l.code)),
       lemmas1277.map (fun l => (l.n, l.code)),
       lemmas1281.map (fun l => (l.n, l.code)),
       lemmas1414.map (fun l => (l.n, l.code)),
       lemmas1517.map (fun l => (l.n, l.code)),
       lemmas1673.map (fun l => (l.n, l.code)),
       lemmas1856.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1929.map (fun l => (l.n, l.code)),
       lemmas1966.map (fun l => (l.n, l.code)),
       lemmas1972.map (fun l => (l.n, l.code)),
       lemmas1978.map (fun l => (l.n, l.code)),
       lemmas2001.map (fun l => (l.n, l.code)),
       lemmas2036.map (fun l => (l.n, l.code)),
       lemmas2053.map (fun l => (l.n, l.code)),
       lemmas2054.map (fun l => (l.n, l.code)),
       lemmas2062.map (fun l => (l.n, l.code)),
       lemmas2068.map (fun l => (l.n, l.code)),
       lemmas2077.map (fun l => (l.n, l.code)),
       lemmas2079.map (fun l => (l.n, l.code)),
       lemmas2132.map (fun l => (l.n, l.code)),
       lemmas2137.map (fun l => (l.n, l.code)),
       lemmas2150.map (fun l => (l.n, l.code)),
       lemmas2164.map (fun l => (l.n, l.code)),
       lemmas2190.map (fun l => (l.n, l.code)),
       lemmas2195.map (fun l => (l.n, l.code)),
       lemmas2241.map (fun l => (l.n, l.code)),
       lemmas2248.map (fun l => (l.n, l.code)),
       lemmas2276.map (fun l => (l.n, l.code)),
       lemmas2307.map (fun l => (l.n, l.code)),
       lemmas2326.map (fun l => (l.n, l.code)),
       lemmas2327.map (fun l => (l.n, l.code)),
       lemmas2354.map (fun l => (l.n, l.code)),
       lemmas2356.map (fun l => (l.n, l.code)),
       lemmas2359.map (fun l => (l.n, l.code)),
       lemmas2360.map (fun l => (l.n, l.code)),
       lemmas2374.map (fun l => (l.n, l.code)),
       lemmas2384.map (fun l => (l.n, l.code)),
       lemmas2402.map (fun l => (l.n, l.code)),
       lemmas2403.map (fun l => (l.n, l.code)),
       lemmas2410.map (fun l => (l.n, l.code)),
       lemmas2411.map (fun l => (l.n, l.code)),
       lemmas2417.map (fun l => (l.n, l.code)),
       lemmas2441.map (fun l => (l.n, l.code)),
       lemmas2444.map (fun l => (l.n, l.code)),
       lemmas2457.map (fun l => (l.n, l.code)),
       lemmas2491.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2505.map (fun l => (l.n, l.code)),
       lemmas2506.map (fun l => (l.n, l.code)),
       lemmas2508.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2516.map (fun l => (l.n, l.code)),
       lemmas2519.map (fun l => (l.n, l.code)),
       lemmas2521.map (fun l => (l.n, l.code))])
    (refs :=
      [(62, 0), (15, 5), (59, 0), (49, 18), (61, 5), (62, 1), (27, 1), (62, 3), (50, 30), (28, 6),
       (38, 15), (62, 2), (40, 5), (25, 5), (13, 21), (62, 5), (26, 21), (2, 29), (24, 2),
       (24, 1), (2, 30), (3, 2), (8, 9), (62, 6), (1, 5), (17, 1), (4, 21), (55, 0), (44, 25),
       (30, 20), (9, 23), (8, 18), (57, 0), (32, 21), (12, 11), (7, 12), (19, 7), (35, 4),
       (18, 7), (21, 4), (43, 19), (5, 0), (23, 7), (33, 2), (5, 1), (42, 31), (31, 16), (62, 7),
       (62, 8), (47, 2), (34, 10), (37, 21), (53, 18), (22, 1), (29, 29), (11, 2), (48, 16),
       (48, 22), (58, 18), (58, 19), (48, 21), (48, 17), (6, 11), (36, 25), (52, 21), (62, 11),
       (45, 8), (41, 2), (46, 28), (20, 9), (56, 27), (61, 29), (51, 21), (39, 28), (60, 11),
       (0, 3), (10, 23), (16, 21), (54, 10), (62, 17), (60, 30), (14, 31), (54, 13)])
    (imports :=
      [(8, 0o143432310413113440431433140143143310314311430342143130133314410),
       (5, 0o114400010434000140430004340100044310),
       (6, 0o343140030341400430313003430410011140300443130),
       (8, 0o311423130313341130414431140411343140234234120313441330111334110),
       (8, 0o341213230343141430124341410443323240131114410133433310121431310),
       (8, 0o332414430433311340334112330241143320113134410434111140341113330),
       (8, 0o333314430144413310113413410221434120344143230344141430143144410),
       (8, 0o243113420211421420114313110431411140342144330433231440141142310),
       (8, 0o322123130113342210413312140143313110443233440113433410412133140),
       (8, 0o234314420313144330141434110443333440131111410344443330144331410),
       (8, 0o413113140134434110434343340134114310313144330423334140114413210),
       (8, 0o434432140122121310434134240314142330141314110342214430311311430),
       (8, 0o343314130111342410434123140423431340412134240324413130112242210),
       (8, 0o141132410133414410113231310242113120443343440212122420144313110),
       (8, 0o333141230214342320413223140344214130131433410121424310122221210),
       (8, 0o441413240132342410433321340141242310241133420123431410122221210),
       (8, 0o322441230124343210244332220221344420311434230111431110423331140),
       (8, 0o131242410143124310114131410322323130124414210232212220244334320),
       (8, 0o343142330123411410441233240212413420324441130212122220231344120),
       (8, 0o143131210313342430421323140241113220431331440421431340222211220),
       (8, 0o132131410244123320114232410312414130123314110241222220243343420),
       (8, 0o431112440311223330121241110342311230424121440232222220243434320),
       (8, 0o412231240411434140311332130314421130343341130311334430124343110),
       (8, 0o331244130141331310124331410434421240123434310134334210211343320),
       (8, 0o313314230114342110244313120223134420311134230314433130422111140),
       (8, 0o313441230414343140224313120443144240131434410121433310123111210),
       (8, 0o131123410343143330122141410412413240312212130323412130143442210),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o132214210341334330112432410431321140343132330414341440124333110),
       (8, 0o131214210134423310434431340132124310144144310244242420123314410),
       (8, 0o112234210313243130443312140331323430114323310424431140423134240),
       (8, 0o314134330113212110323344130112413210232323120144132310132442410),
       (8, 0o122212310144433210443412440331124430133143310442341340233113420),
       (8, 0o143134310422433440121333210441212240112341410344331130133322410),
       (8, 0o141332410144314410144431410314234430133334110242144320144323410),
       (8, 0o124232110124344210141434210132424410133331310342442330114343410),
       (8, 0o231414320342312330331121430443142340313131430314113130432213140),
       (8, 0o134434410432314340311314330142342110332331430434132340144132310),
       (8, 0o444431240313341430224124120313443230414334140411413140321244130),
       (8, 0o244133320443333440343144430313313430122333110413313240433432140),
       (8, 0o341413430121441410124431210122341210212144220333442130141332310),
       (8, 0o314132430112123110244134120244212420143314410342214430143323410),
       (8, 0o431241340442113340314111430433422140133414310211113320433143140),
       (8, 0o144331110121344410144324210431131440132334310441431340314212430),
       (8, 0o312243430121314110341232230113421410224431120313123230144344110),
       (8, 0o321144430344113230112421410342314130321412430234142220143231310),
       (8, 0o411341340113214110413241140334333130144423310341124430134434410),
       (8, 0o144143310214323420321134130311414230443431140343211430133343410),
       (8, 0o441413340321413430311141230444341140334141430233114320133434310),
       (8, 0o431134140343133330441411440343313430122311410344343230113132410),
       (8, 0o134313310113443310441224140334433430144141310313424430133244110),
       (8, 0o443143340134133410133433310142214310114413410443342140133324410),
       (8, 0o441243340114333410313111130443424140133433410413313340433143140),
       (8, 0o443113340113214410344333130112213410343124130443132440134323410),
       (8, 0o414314340321131130134444210333331330444114340224343420131434210),
       (8, 0o143143110334344430431333340414414340122431110433434240114342310),
       (8, 0o334111430441114340133434410313211330241113120441143440144321410),
       (8, 0o334141330134142310444344340111314410231414120331431330132431310),
       (8, 0o341314230114413410213311120233134120313143330444133140123113410),
       (8, 0o314443330413114140341324130124143410214411220443134140134214410),
       (8, 0o213443120214433120414133140312444130331444130433312340113341310),
       (8, 0o313141330411342140421313140443411240233431420131433310132143310),
       (8, 0o111443210441324140314411430134141110332434330113244310224112120),
       (8, 0o334441130131124310143234310112441410313413130321222130214343220),
       (8, 0o421433240133112210413311340434143140112313310423134140122112210),
       (8, 0o344112430343411430311424430114213110432141140312144330241222120),
       (8, 0o143412310113424410421433140412443240321141130232242220134341310),
       (8, 0o133442110414123340213243120433144140313413330112223110213413120),
       (8, 0o143341410322221430133213210114332310431423140311224330441131140),
       (8, 0o412433240313111130144342110122343410112314210433132140321432330),
       (8, 0o334421230411342340111324110343141130442231440311433430122212110),
       (8, 0o214433120221231120134134210333141330144324310243313420211314420),
       (8, 0o134143110113342310324234130133213210442434340113423410212322120),
       (8, 0o213342420433114140434133340412133340121414110232112220244311320),
       (8, 0o141334410324324430214311220423134140113334210314233130244113120),
       (8, 0o111443310343443130313441430411343140134443110343441330133434410),
       (8, 0o114343310443131140334344430114333310344414130433334440131434310),
       (8, 0o331144230414313340334431130434114340134434310344144330123314410),
       (8, 0o431431140433311340334411330443243340141334410321143430311121230),
       (8, 0o322112230334411230434332340411314340344144130332131430221334320),
       (8, 0o323443330241312220121333410434441240133431310433134340132343310),
       (8, 0o113443310421124140443233240141441410343413430313221430134343110),
       (8, 0o314341230434411140433424340433134340131443310421143340421211240)])
    (CycleCode.dead_cons dead217 <|
      CycleCode.dead_cons dead633 <|
      CycleCode.dead_cons dead948 <|
      CycleCode.dead_cons dead949 <|
      CycleCode.dead_cons dead950 <|
      CycleCode.dead_cons dead951 <|
      CycleCode.dead_cons dead1218 <|
      CycleCode.dead_cons dead1246 <|
      CycleCode.dead_cons dead1264 <|
      CycleCode.dead_cons dead1277 <|
      CycleCode.dead_cons dead1281 <|
      CycleCode.dead_cons dead1414 <|
      CycleCode.dead_cons dead1517 <|
      CycleCode.dead_cons dead1673 <|
      CycleCode.dead_cons dead1856 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1929 <|
      CycleCode.dead_cons dead1966 <|
      CycleCode.dead_cons dead1972 <|
      CycleCode.dead_cons dead1978 <|
      CycleCode.dead_cons dead2001 <|
      CycleCode.dead_cons dead2036 <|
      CycleCode.dead_cons dead2053 <|
      CycleCode.dead_cons dead2054 <|
      CycleCode.dead_cons dead2062 <|
      CycleCode.dead_cons dead2068 <|
      CycleCode.dead_cons dead2077 <|
      CycleCode.dead_cons dead2079 <|
      CycleCode.dead_cons dead2132 <|
      CycleCode.dead_cons dead2137 <|
      CycleCode.dead_cons dead2150 <|
      CycleCode.dead_cons dead2164 <|
      CycleCode.dead_cons dead2190 <|
      CycleCode.dead_cons dead2195 <|
      CycleCode.dead_cons dead2241 <|
      CycleCode.dead_cons dead2248 <|
      CycleCode.dead_cons dead2276 <|
      CycleCode.dead_cons dead2307 <|
      CycleCode.dead_cons dead2326 <|
      CycleCode.dead_cons dead2327 <|
      CycleCode.dead_cons dead2354 <|
      CycleCode.dead_cons dead2356 <|
      CycleCode.dead_cons dead2359 <|
      CycleCode.dead_cons dead2360 <|
      CycleCode.dead_cons dead2374 <|
      CycleCode.dead_cons dead2384 <|
      CycleCode.dead_cons dead2402 <|
      CycleCode.dead_cons dead2403 <|
      CycleCode.dead_cons dead2410 <|
      CycleCode.dead_cons dead2411 <|
      CycleCode.dead_cons dead2417 <|
      CycleCode.dead_cons dead2441 <|
      CycleCode.dead_cons dead2444 <|
      CycleCode.dead_cons dead2457 <|
      CycleCode.dead_cons dead2491 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2505 <|
      CycleCode.dead_cons dead2506 <|
      CycleCode.dead_cons dead2508 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2516 <|
      CycleCode.dead_cons dead2519 <|
      CycleCode.dead_cons dead2521 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
