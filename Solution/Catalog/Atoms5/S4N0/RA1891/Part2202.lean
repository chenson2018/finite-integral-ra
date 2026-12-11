/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part99
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part115
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part203
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part249
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part325
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part369
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part432
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part444
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part580
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part641
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part704
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part753
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part768
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part780
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part795
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part892
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part928
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part983
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1116
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1144
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1197
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1222
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1274
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1310
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1320
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1370
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1382
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1384
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1422
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1437
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1469
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1490
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1561
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1638
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1698
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1765
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1841
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1858
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1859
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1860
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1863
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1864
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1865
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1895
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1935
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1945
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1957
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2031
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2036
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2060
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2074
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2077
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2104
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2109
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2120
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2124
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2130
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2202
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2202. -/
def lemmas2202 : List CycleCode.ChunkLemma :=
  [⟨8, 0o433123140343134330143443410134313410423213340143344210114433410, 0, 1, 3, 3,
    [0x01246125870, 0x10316458270, 0x20361208354, 0x30400685401, 0x41100007184, 0x50020415368,
    0x60004152368], [0, 1, 2, 3, 4, 5, 0, 6, 6]⟩,
   ⟨8, 0o443113440313243430322413130314413230344122130413444440143144110, 0, 1, 3, 3,
    [0x71274365801, 0x80167142083, 0x90070613458, 0xa1781647053, 0xb0648367510, 0xc0781460573,
    0xd0301768324, 0x30400683710, 0xe1262574810, 0xf0658406712, 0x100787035216, 0x30400784601,
    0x111608753416, 0x120534875610, 0x41300058064, 0x41300068450, 0x130207146853, 0x141571842065,
    0x151524871056], [0, 1, 1, 2, 3, 4, 5, 0, 6, 6, 7, 4, 7, 5, 8, 9, 10, 11, 2, 10, 12, 13, 7, 8,
    14, 15, 16, 7, 5, 17, 7, 18]⟩,
   ⟨8, 0o443314340133433410142333310211233420444142140334331430133324310, 0, 1, 4, 3,
    [0x41200027810, 0x161401387265, 0x171668723510, 0x31100721486, 0x180517830625,
    0x191023641078], [0, 0, 0, 0, 1, 2, 1, 2, 1, 3, 4, 5]⟩,
   ⟨8, 0o211243120413213140334441130443323340134424410333143330113434310, 0, 1, 3, 4,
    [0x41300028310, 0x30200325801, 0x1a0785103247, 0x1b1117403285, 0x1c0474582301], [0, 0, 0, 1,
    2, 3, 4]⟩,
   ⟨8, 0o114234310334124130444334340133324410141314310444233440134331410, 0, 1, 4, 3,
    [0x41200057810, 0x1d1204301857, 0x1e1780243157, 0x30200752810, 0x40100032085], [0, 1, 2, 0, 3,
    3, 1, 4, 4, 4]⟩,
   ⟨8, 0o314413330431321140344124330343341430144134410343213430131234410, 0, 1, 3, 4,
    [0x1f1210435827, 0x40200057863, 0x201638712450, 0x31200234810, 0x41300078210, 0x40200036875,
    0x41300068072, 0x41100036284, 0x40200032810, 0x40300058132, 0x30500873210, 0x210784721305],
    [0, 1, 2, 2, 3, 4, 5, 4, 6, 7, 4, 6, 7, 7, 4, 4, 8, 8, 8, 8, 8, 9, 9, 10, 11, 10, 11]⟩,
   ⟨8, 0o324343130231441220221244320334431230144441310343424430111444410, 0, 1, 3, 4,
    [0x220017452308, 0x231073012548, 0x31300108723, 0x241027153048, 0x40200032810,
    0x251453284710], [0, 1, 2, 3, 2, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5]⟩,
   ⟨8, 0o434133340323344330322414230214113220143332110443444440134113410, 0, 1, 4, 3,
    [0x41200073810, 0x31500827310, 0x40300028310, 0x261534870216, 0x270424087361, 0x281125371086,
    0x291157023186, 0x30200376810, 0x2a0784726310], [0, 1, 2, 2, 3, 3, 4, 0, 5, 0, 6, 0, 5, 7, 8,
    7]⟩,
   ⟨8, 0o433334440313433330124443110114333210414344140134344110143434310, 0, 1, 4, 3,
    [0x41200064810, 0x31500856410, 0x2b0115063487, 0x40300058410, 0x30200467810, 0x2c1056430178,
    0x2d1126014587, 0x30100430187, 0x41100010286, 0x30000126478, 0x2e1106253187], [0, 1, 0, 2, 3,
    3, 3, 3, 4, 5, 0, 0, 3, 3, 4, 0, 1, 0, 6, 3, 3, 7, 7, 8, 1, 8, 2, 3, 3, 8, 9, 10, 8, 1, 8, 10,
    3, 3, 8, 7, 0, 0, 3, 3, 4, 0, 0, 3, 3, 4, 0, 0, 3, 7]⟩,
   ⟨8, 0o234331420141134310344444430443331440233314420131343310144433310, 0, 1, 3, 4,
    [0x41300038610, 0x40200056810, 0x30500835610, 0x31200654810, 0x2f1784357610, 0x2b1113052684,
    0x31100620184, 0x301023560148, 0x2e0105732184, 0x311175106284], [0, 0, 1, 1, 0, 2, 2, 0, 0, 0,
    3, 3, 1, 1, 4, 5, 5, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 1, 0, 2, 2, 6, 6, 1, 1, 7, 8, 6, 9, 8]⟩,
   ⟨8, 0o343134430441433440331333430114411310441341140344334430143341410, 0, 1, 3, 4,
    [0x320201765842, 0x41300058210, 0x31500845201, 0x330201657842, 0x40200042810, 0x30200257801,
    0x341210746852], [0, 1, 1, 2, 1, 1, 3, 4, 4, 5, 4, 4, 4, 4, 5, 6]⟩,
   ⟨8, 0o312344130134134110343442330344434430431413440334344330114441310, 0, 1, 3, 4,
    [0x41300028610, 0x40200056810, 0x30200624801, 0x41100001382, 0x31500831062, 0x351021605348,
    0x360541803562, 0x31500852601, 0x370343028156, 0x380000306548, 0x341784215630], [0, 1, 0, 0,
    2, 2, 1, 3, 3, 3, 3, 0, 4, 1, 5, 5, 5, 4, 4, 6, 6, 1, 7, 8, 8, 9, 9, 10]⟩,
   ⟨8, 0o311444430444433140311431430113144110213441120334343130143313310, 0, 1, 4, 3,
    [0x41200025810, 0x40300078510, 0x30500827501, 0x41100010386, 0x31200576801, 0x391618072654,
    0x3a1112704586, 0x3b1112375086, 0x3c0608276154, 0x3d1576821054, 0x3e1015730268,
    0x3f0042015768, 0x400031045768], [0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0,
    1, 2, 4, 5, 4, 6, 1, 7, 8, 9, 10, 11, 4, 5, 12, 4, 6, 1, 10]⟩,
   ⟨8, 0o432413240341344330314412430143341110434134440333443330124134310, 0, 1, 3, 4,
    [0x41300048310, 0x40200063810, 0x30500846310], [0, 0, 0, 0, 1, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0,
    0, 0]⟩,
   ⟨8, 0o434143340132143310334444330234112320341414330333444430133411310, 0, 1, 4, 3,
    [0x41200026810, 0x40100001385, 0x30500825601, 0x31200657801, 0x350051602478, 0x30500841065,
    0x371374058126, 0x381000402678], [0, 0, 0, 0, 1, 2, 1, 2, 3, 1, 4, 5, 1, 6, 7]⟩,
   ⟨8, 0o342314430414433440131332110234134320344141330344334430143314410, 0, 1, 3, 4,
    [0x321210637852, 0x41300058210, 0x31200276810, 0x340201653872, 0x40200072810, 0x30500857210,
    0x331210376852], [0, 0, 1, 1, 1, 1, 2, 3, 4, 5, 4, 6, 4, 4]⟩,
   ⟨8, 0o334314430432344340444334340313332430114134110434433140144334310, 0, 1, 4, 3,
    [0x41200042810, 0x31200275801, 0x340210546872, 0x41400085731, 0x40300078210, 0x30500847201,
    0x331201675842], [0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 3, 4, 5, 4, 4, 6, 4, 4, 5, 4, 4, 4, 4,
    4]⟩,
   ⟨8, 0o124123410434344240414314340313314130122234110313433230144132110, 0, 1, 3, 4,
    [0x41100001584, 0x41100024086, 0x31200764810, 0x40200067810], [0, 1, 2, 0, 3]⟩]

/-- The networks of the lemmas of part 2202 are well formed and occur in no representation. -/
theorem dead2202 : ∀ p ∈ lemmas2202.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas99.map (fun l => (l.n, l.code)),
       lemmas115.map (fun l => (l.n, l.code)),
       lemmas203.map (fun l => (l.n, l.code)),
       lemmas249.map (fun l => (l.n, l.code)),
       lemmas325.map (fun l => (l.n, l.code)),
       lemmas369.map (fun l => (l.n, l.code)),
       lemmas432.map (fun l => (l.n, l.code)),
       lemmas444.map (fun l => (l.n, l.code)),
       lemmas580.map (fun l => (l.n, l.code)),
       lemmas641.map (fun l => (l.n, l.code)),
       lemmas704.map (fun l => (l.n, l.code)),
       lemmas753.map (fun l => (l.n, l.code)),
       lemmas768.map (fun l => (l.n, l.code)),
       lemmas780.map (fun l => (l.n, l.code)),
       lemmas795.map (fun l => (l.n, l.code)),
       lemmas892.map (fun l => (l.n, l.code)),
       lemmas928.map (fun l => (l.n, l.code)),
       lemmas983.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1116.map (fun l => (l.n, l.code)),
       lemmas1144.map (fun l => (l.n, l.code)),
       lemmas1197.map (fun l => (l.n, l.code)),
       lemmas1222.map (fun l => (l.n, l.code)),
       lemmas1274.map (fun l => (l.n, l.code)),
       lemmas1310.map (fun l => (l.n, l.code)),
       lemmas1320.map (fun l => (l.n, l.code)),
       lemmas1370.map (fun l => (l.n, l.code)),
       lemmas1382.map (fun l => (l.n, l.code)),
       lemmas1384.map (fun l => (l.n, l.code)),
       lemmas1422.map (fun l => (l.n, l.code)),
       lemmas1437.map (fun l => (l.n, l.code)),
       lemmas1469.map (fun l => (l.n, l.code)),
       lemmas1490.map (fun l => (l.n, l.code)),
       lemmas1515.map (fun l => (l.n, l.code)),
       lemmas1561.map (fun l => (l.n, l.code)),
       lemmas1638.map (fun l => (l.n, l.code)),
       lemmas1698.map (fun l => (l.n, l.code)),
       lemmas1765.map (fun l => (l.n, l.code)),
       lemmas1841.map (fun l => (l.n, l.code)),
       lemmas1858.map (fun l => (l.n, l.code)),
       lemmas1859.map (fun l => (l.n, l.code)),
       lemmas1860.map (fun l => (l.n, l.code)),
       lemmas1863.map (fun l => (l.n, l.code)),
       lemmas1864.map (fun l => (l.n, l.code)),
       lemmas1865.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1895.map (fun l => (l.n, l.code)),
       lemmas1935.map (fun l => (l.n, l.code)),
       lemmas1945.map (fun l => (l.n, l.code)),
       lemmas1957.map (fun l => (l.n, l.code)),
       lemmas2031.map (fun l => (l.n, l.code)),
       lemmas2036.map (fun l => (l.n, l.code)),
       lemmas2060.map (fun l => (l.n, l.code)),
       lemmas2074.map (fun l => (l.n, l.code)),
       lemmas2077.map (fun l => (l.n, l.code)),
       lemmas2104.map (fun l => (l.n, l.code)),
       lemmas2109.map (fun l => (l.n, l.code)),
       lemmas2120.map (fun l => (l.n, l.code)),
       lemmas2124.map (fun l => (l.n, l.code)),
       lemmas2130.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code))])
    (refs :=
      [(12, 28), (20, 3), (0, 18), (60, 0), (45, 5), (4, 18), (4, 19), (57, 12), (35, 26),
       (23, 15), (58, 25), (41, 4), (48, 12), (25, 0), (5, 4), (42, 18), (2, 24), (14, 31),
       (22, 15), (37, 18), (21, 14), (30, 22), (26, 21), (34, 11), (38, 10), (53, 10), (29, 2),
       (50, 2), (36, 18), (24, 23), (40, 20), (59, 5), (55, 2), (15, 0), (8, 9), (1, 12), (3, 3),
       (39, 12), (19, 9), (31, 26), (11, 22), (17, 29), (33, 3), (16, 7), (44, 0), (9, 24),
       (47, 6), (43, 31), (52, 1), (16, 20), (59, 2), (6, 20), (46, 3), (38, 26), (27, 27),
       (32, 31), (18, 16), (49, 7), (13, 15), (7, 18), (54, 0), (28, 2), (10, 29), (56, 12),
       (51, 16)])
    (imports :=
      [(8, 0o334134430414133340134414110432314340143314310344342430143133410),
       (8, 0o344313130431144440143334310333431430443113340243433420114343410),
       (8, 0o314133430113244110444334140334313430144324310413434440144334110),
       (6, 0o134430010413300340144004110340043430100334410),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o431341440314343330411441140423334140431431240321443330143431210),
       (8, 0o314434330413144140412334140343443130414312440324433130134344210),
       (8, 0o413333440414433140421333140414334240113341110443334140143333410),
       (8, 0o441231340331441430441341340144321410113341410341434130131433410),
       (8, 0o443134440314413430431313140444314340323341430344134230143133410),
       (8, 0o413344440334133130134443310434434340331414330134344310243441320),
       (8, 0o331334430414133340312441130434334140434312340414344340143434110),
       (8, 0o341314430441434440143331410334331430144143310424334440144334210),
       (8, 0o143341410343444430441133440132133410134441310331412330144314310),
       (8, 0o243113420211331420341313130434311440433131340443334340141133410),
       (8, 0o131344210431434340413411340341131130442443440314341430424112140),
       (8, 0o133143410414134340411133140234314120243411320423314440444333240),
       (8, 0o431331440113143310314431130243433120434314440311443330343344130),
       (8, 0o341234430133144410144331310443423440341314430434433440144341310),
       (8, 0o414331440334141130443444340133334410433313340441443340241433420),
       (8, 0o414133340433133140334314330131413310122314310413331240433142140),
       (8, 0o131312210343341330144331410433333440133134310142433310421333440),
       (8, 0o133444410343444330143433410131343410133443310324441330144333210),
       (8, 0o133414410431343340143343310324441430333133230444434340143443410),
       (8, 0o434133340133414310341444330434413440333341330413144340234443120),
       (8, 0o331441330423344340444311240124243410134434210431434340134124310),
       (8, 0o343411430443431440133333410433143340142143310441333440141312410),
       (8, 0o441443340112341410433141140344342330114433410333414130131434310),
       (8, 0o113421310314433130143443110433444440133243310431343340133443310),
       (7, 0o144133010134320410134404310443014340310334430103243110),
       (8, 0o311443430341144130413341440143341110332413430433433340144432310),
       (8, 0o143134410432434440441333340341312430131341410134331310144331310),
       (8, 0o433143340331144330413143340441111140333413430443411340234413420),
       (8, 0o144433310443333440134314410314443330411334140443334140233141420),
       (8, 0o342341430424311440233412220124134310143433210411144440341113130),
       (8, 0o414323340331241130133344310423331340144223210213433420131434110),
       (8, 0o341134430424133440231331220232114320344311330344332430143314410),
       (8, 0o211222320144433110343431430113424410333243130412343340133343110),
       (8, 0o211413420131132110334411330444341340313114430343344130342133430),
       (8, 0o143313410134224410433413340411334340143123110343241430444133440),
       (8, 0o214334420243114120134444410443333340143314410334143430144433310),
       (8, 0o412234440441433140341332430134421410344341330434334440143344310),
       (8, 0o143143410412241440341333130314412430344421130433434440141344310),
       (8, 0o413143440432133140343443330314412430113413110333344130143443310),
       (8, 0o412334440144433110143432410314134430133343110344344330143313410),
       (8, 0o341131430441433440143331410334311430144343310441334440143334410),
       (8, 0o443313340344433430331443430234434320144141310433344440133444310),
       (8, 0o134143410343344330341444430413313440213431120433443140144433310),
       (8, 0o231413320314433330133441110343144330144143410433343440133414310),
       (8, 0o413241340331344130141343310344421430133431410331434330134443310),
       (8, 0o143334410433443440341333330414433440431341140314434330143341110),
       (8, 0o133434410334443330431443340443144340133341410334443330143413310),
       (8, 0o133434410334443330441343340344144430133341410334434330143413310),
       (8, 0o414433340413433140313414130313443130344343130413343440133144110),
       (8, 0o414333440413433140313444130144333110444343440133344410143434310),
       (8, 0o344143330143344410331444430433113340431431340433443340134411310),
       (6, 0o144330010444300440133004410330034330100333310),
       (8, 0o413443440343142130344413430341143430311414430333441130442111340),
       (8, 0o431434440341133330311441430143441110433311440434343340143443310),
       (8, 0o413314440231433120314133330134431110433144340344314330143343410),
       (8, 0o434313140431311340443114340341131430344133430433111440311114330),
       (8, 0o443331140134433410343413330441134440134343410411341340413114140),
       (8, 0o331144430114133310333441130423314340443413240334343430143433310),
       (8, 0o113314210331444130134343310443331340141144410334433430124431310),
       (8, 0o131144410134433310134341310314414330141444110334334430143441310)])
    (CycleCode.dead_cons dead99 <|
      CycleCode.dead_cons dead115 <|
      CycleCode.dead_cons dead203 <|
      CycleCode.dead_cons dead249 <|
      CycleCode.dead_cons dead325 <|
      CycleCode.dead_cons dead369 <|
      CycleCode.dead_cons dead432 <|
      CycleCode.dead_cons dead444 <|
      CycleCode.dead_cons dead580 <|
      CycleCode.dead_cons dead641 <|
      CycleCode.dead_cons dead704 <|
      CycleCode.dead_cons dead753 <|
      CycleCode.dead_cons dead768 <|
      CycleCode.dead_cons dead780 <|
      CycleCode.dead_cons dead795 <|
      CycleCode.dead_cons dead892 <|
      CycleCode.dead_cons dead928 <|
      CycleCode.dead_cons dead983 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1116 <|
      CycleCode.dead_cons dead1144 <|
      CycleCode.dead_cons dead1197 <|
      CycleCode.dead_cons dead1222 <|
      CycleCode.dead_cons dead1274 <|
      CycleCode.dead_cons dead1310 <|
      CycleCode.dead_cons dead1320 <|
      CycleCode.dead_cons dead1370 <|
      CycleCode.dead_cons dead1382 <|
      CycleCode.dead_cons dead1384 <|
      CycleCode.dead_cons dead1422 <|
      CycleCode.dead_cons dead1437 <|
      CycleCode.dead_cons dead1469 <|
      CycleCode.dead_cons dead1490 <|
      CycleCode.dead_cons dead1515 <|
      CycleCode.dead_cons dead1561 <|
      CycleCode.dead_cons dead1638 <|
      CycleCode.dead_cons dead1698 <|
      CycleCode.dead_cons dead1765 <|
      CycleCode.dead_cons dead1841 <|
      CycleCode.dead_cons dead1858 <|
      CycleCode.dead_cons dead1859 <|
      CycleCode.dead_cons dead1860 <|
      CycleCode.dead_cons dead1863 <|
      CycleCode.dead_cons dead1864 <|
      CycleCode.dead_cons dead1865 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1895 <|
      CycleCode.dead_cons dead1935 <|
      CycleCode.dead_cons dead1945 <|
      CycleCode.dead_cons dead1957 <|
      CycleCode.dead_cons dead2031 <|
      CycleCode.dead_cons dead2036 <|
      CycleCode.dead_cons dead2060 <|
      CycleCode.dead_cons dead2074 <|
      CycleCode.dead_cons dead2077 <|
      CycleCode.dead_cons dead2104 <|
      CycleCode.dead_cons dead2109 <|
      CycleCode.dead_cons dead2120 <|
      CycleCode.dead_cons dead2124 <|
      CycleCode.dead_cons dead2130 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
