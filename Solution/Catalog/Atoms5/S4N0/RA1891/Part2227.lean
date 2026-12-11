/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part304
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part482
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part537
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part656
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part717
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part817
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part982
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1037
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1061
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1144
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1164
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1226
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1252
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1320
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1350
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1375
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1396
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1402
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1463
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1528
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1549
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1596
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1612
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1672
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1732
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1848
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1861
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1864
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1869
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1908
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1925
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1930
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1932
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1959
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1966
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2038
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2063
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2068
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2070
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2091
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2135
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2160
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2177
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2188
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2199
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2209
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2210
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2213
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2218
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2219
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2220
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2222
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2223
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2227
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2227. -/
def lemmas2227 : List CycleCode.ChunkLemma :=
  [⟨8, 0o314433130134144110323324330114344210333313130413434340114233110, 0, 1, 4, 2,
    [0x01202471836, 0x11136157084], [0, 1]⟩,
   ⟨8, 0o144313310134341410312334330314134130412132140323434130131312210, 0, 1, 3, 4,
    [0x20668531027], [0]⟩,
   ⟨8, 0o134211210412433340413314140133422110133143310441333340123143410, 0, 1, 3, 4,
    [0x31527854301, 0x41110657284, 0x50200462801, 0x60658021364, 0x71100001586, 0x80075016428,
    0x91340618523, 0xa1784627105, 0xb0227641805, 0xc0006432518], [0, 1, 2, 3, 4, 5, 6, 6, 7, 8,
    9]⟩,
   ⟨8, 0o112133310314143130432442140423314340213312220213443120133433110, 0, 1, 4, 3,
    [0x71200046810, 0x50200645810, 0xd0067351408, 0x51500830164, 0x60638150746, 0xc0014675308,
    0x71100010384, 0xe0362308157, 0xf0550863147], [0, 1, 2, 3, 4, 5, 6, 6, 7, 8, 0, 0, 1, 2, 6,
    6]⟩,
   ⟨8, 0o414141340433314140341334330124413410443431240241134420134343410, 0, 1, 2, 3,
    [0x00217360845], [0]⟩,
   ⟨8, 0o441331440113443410311431130343433130414341440331443130143344310, 0, 1, 4, 4,
    [0x100047015328, 0x111050316248, 0x120430781425, 0x70100017085, 0x131021063548,
    0x140112450683], [0, 1, 2, 3, 4, 5, 3]⟩,
   ⟨8, 0o324314430334144230413444340433134140333113330444443340244413420, 0, 1, 3, 2,
    [0x150786324075, 0x71400083240, 0x160267420853, 0x171628764035, 0x181678402653,
    0x191324678053, 0x50400685304, 0x1a1782406753, 0x1b1440682375], [0, 1, 2, 3, 4, 5, 6, 6, 7,
    8]⟩,
   ⟨8, 0o344141430341143430123424410233111220224413320411443240443214140, 0, 1, 3, 3,
    [0x1c0785416732, 0x70200026871, 0x1d1628560471, 0x1e1021674358, 0x1f0504862517,
    0x200446582071, 0x210326358017, 0x221608654217, 0x231245062817, 0x240117623085,
    0x251628530617, 0x260506842517], [0, 1, 1, 1, 2, 3, 1, 4, 1, 5, 1, 6, 7, 8, 9, 10, 11]⟩,
   ⟨8, 0o314313430311344130144134110343131430344134430433413440344314330, 0, 1, 3, 2,
    [0x271527801536, 0x71400082340, 0x281136704582, 0x290215027863, 0x2a1076043528,
    0x2b1783054672, 0x2c0072403618, 0x2d1781306472, 0x2e1658270463], [0, 1, 1, 2, 3, 4, 5, 6, 7,
    8, 6]⟩,
   ⟨8, 0o443243340341331430321133430134421210123431310443314240131343410, 0, 1, 4, 3,
    [0x71100010587, 0x2f1260347852, 0x300376048352, 0x311176230184], [0, 0, 0, 1, 2, 3, 0, 0, 0]⟩,
   ⟨8, 0o334314130231212320144434310413331440133124110134143310112333310, 0, 1, 4, 3,
    [0x71200045810, 0x320786073154, 0x330554831670, 0x341534871502, 0x350341358702], [0, 1, 2, 0,
    0, 0, 0, 3, 4, 0, 0, 0]⟩,
   ⟨8, 0o231334120143344310212311420143333110443332440314433430114133110, 0, 1, 2, 4,
    [0x361151036482, 0x371572863041, 0x381471683402, 0x391678320641, 0x3a1064352018,
    0x3b1373468120, 0x3c0135416082, 0x3d0648617320, 0x3e0781634720, 0x3f1030416528,
    0x401321058346, 0x411020134568, 0x420231465820, 0x430104123586, 0x440024105368,
    0x451246351820], [0, 0, 1, 2, 3, 4, 5, 2, 6, 6, 7, 8, 7, 9, 9, 10, 10, 11, 12, 13, 14, 14,
    15]⟩]

/-- The networks of the lemmas of part 2227 are well formed and occur in no representation. -/
theorem dead2227 : ∀ p ∈ lemmas2227.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas304.map (fun l => (l.n, l.code)),
       lemmas482.map (fun l => (l.n, l.code)),
       lemmas537.map (fun l => (l.n, l.code)),
       lemmas656.map (fun l => (l.n, l.code)),
       lemmas717.map (fun l => (l.n, l.code)),
       lemmas817.map (fun l => (l.n, l.code)),
       lemmas982.map (fun l => (l.n, l.code)),
       lemmas1037.map (fun l => (l.n, l.code)),
       lemmas1061.map (fun l => (l.n, l.code)),
       lemmas1144.map (fun l => (l.n, l.code)),
       lemmas1164.map (fun l => (l.n, l.code)),
       lemmas1226.map (fun l => (l.n, l.code)),
       lemmas1231.map (fun l => (l.n, l.code)),
       lemmas1252.map (fun l => (l.n, l.code)),
       lemmas1320.map (fun l => (l.n, l.code)),
       lemmas1350.map (fun l => (l.n, l.code)),
       lemmas1375.map (fun l => (l.n, l.code)),
       lemmas1396.map (fun l => (l.n, l.code)),
       lemmas1402.map (fun l => (l.n, l.code)),
       lemmas1463.map (fun l => (l.n, l.code)),
       lemmas1528.map (fun l => (l.n, l.code)),
       lemmas1549.map (fun l => (l.n, l.code)),
       lemmas1596.map (fun l => (l.n, l.code)),
       lemmas1612.map (fun l => (l.n, l.code)),
       lemmas1672.map (fun l => (l.n, l.code)),
       lemmas1732.map (fun l => (l.n, l.code)),
       lemmas1848.map (fun l => (l.n, l.code)),
       lemmas1861.map (fun l => (l.n, l.code)),
       lemmas1864.map (fun l => (l.n, l.code)),
       lemmas1869.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1908.map (fun l => (l.n, l.code)),
       lemmas1925.map (fun l => (l.n, l.code)),
       lemmas1930.map (fun l => (l.n, l.code)),
       lemmas1932.map (fun l => (l.n, l.code)),
       lemmas1959.map (fun l => (l.n, l.code)),
       lemmas1966.map (fun l => (l.n, l.code)),
       lemmas2038.map (fun l => (l.n, l.code)),
       lemmas2063.map (fun l => (l.n, l.code)),
       lemmas2068.map (fun l => (l.n, l.code)),
       lemmas2070.map (fun l => (l.n, l.code)),
       lemmas2091.map (fun l => (l.n, l.code)),
       lemmas2135.map (fun l => (l.n, l.code)),
       lemmas2160.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2177.map (fun l => (l.n, l.code)),
       lemmas2188.map (fun l => (l.n, l.code)),
       lemmas2199.map (fun l => (l.n, l.code)),
       lemmas2209.map (fun l => (l.n, l.code)),
       lemmas2210.map (fun l => (l.n, l.code)),
       lemmas2213.map (fun l => (l.n, l.code)),
       lemmas2218.map (fun l => (l.n, l.code)),
       lemmas2219.map (fun l => (l.n, l.code)),
       lemmas2220.map (fun l => (l.n, l.code)),
       lemmas2222.map (fun l => (l.n, l.code)),
       lemmas2223.map (fun l => (l.n, l.code))])
    (refs :=
      [(54, 20), (25, 1), (54, 21), (2, 12), (22, 10), (44, 0), (18, 1), (30, 5), (28, 29),
       (35, 30), (27, 16), (46, 12), (54, 25), (54, 26), (14, 12), (50, 28), (31, 19), (0, 28),
       (15, 8), (3, 25), (55, 2), (52, 11), (8, 5), (13, 1), (13, 2), (24, 15), (9, 3), (16, 8),
       (43, 27), (53, 22), (7, 29), (49, 29), (49, 27), (39, 28), (49, 28), (48, 22), (47, 21),
       (42, 18), (17, 25), (6, 28), (36, 27), (5, 26), (45, 4), (1, 28), (29, 14), (54, 29),
       (38, 15), (37, 19), (26, 13), (52, 12), (51, 28), (38, 20), (11, 10), (19, 0), (41, 20),
       (23, 27), (32, 6), (12, 27), (52, 28), (33, 7), (10, 19), (33, 9), (33, 8), (34, 22),
       (20, 31), (40, 10), (34, 23), (40, 11), (21, 15), (4, 24)])
    (imports :=
      [(8, 0o141134310143241410331141430413413340243321120414413440331443130),
       (8, 0o342344130314314430441232140122434410143431210344122430114343410),
       (8, 0o314413130134314110133244310124344310133133210233124320114433310),
       (8, 0o114413310243221120113434410311443130134123110443241340131344410),
       (8, 0o144133410412343440313314130444312140123333410143434210143133410),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o113314410314444130413343140414334140333143130214434320144433110),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o321141230134433210134431310334414330144444310341344430123344410),
       (8, 0o314134130414134140433324140343414330143313410414333440114243110),
       (8, 0o314234130143433110314434430133423110124344310144343210113344410),
       (8, 0o143434310141123410134343410344441330413314440314234130133443110),
       (8, 0o343411330124434410134343210113444310343144130311333430434443140),
       (8, 0o143413410113234410314313130444343140313124430313334130444133140),
       (8, 0o143343110211223420331313130414331340314421130433234140113134310),
       (8, 0o413344140433133140433443340441133340141413410334341430213411320),
       (8, 0o143334110414333440134343110413434340113334110414333140113443110),
       (8, 0o413114440314433130143423110344314430314143430314344130143234110),
       (8, 0o431134140441433340311341430414311140334341130434334340113434310),
       (8, 0o443313340131343410434333340411431340142134110443431440133342410),
       (8, 0o334144130413444340341334130311113430344441130334431430214314320),
       (8, 0o411134440413433140343311130341313430144343410444331440243134420),
       (8, 0o331413430414123340311441130443344140343111430413243440143433110),
       (8, 0o311434430311413130433421140433441340133343310434143340143243310),
       (8, 0o133142410143331310144333410333413430144434310432333440141344310),
       (8, 0o411334440431133140433431340332431330431313340344342330143341410),
       (8, 0o344313130431144440143334310333431430443113340243433420114343410),
       (8, 0o144433310343433430313444430313343130414343140413343140233434120),
       (8, 0o313431130143423110344233430412443440311344130141222110213341420),
       (8, 0o141143310434114440421331340434314240133411310343134330134333410),
       (8, 0o313424130314234130431433140313444330211221120244343120414341440),
       (8, 0o133124410243134320411313440134313110344211330444334440144134410),
       (8, 0o412314340341334130332442430131331310144132310444341440134434410),
       (8, 0o123314410134343210214213320124434110334134230444424340143144410),
       (8, 0o442113340112441410431342140143312310443141440333433430131433310),
       (8, 0o113424310244133120414333440113444110433214140434333340133343310),
       (8, 0o144243410341414430113434410213321120432443140323143330144332210),
       (8, 0o442113340144343410224332420312114230433134140343432330133313410),
       (8, 0o331124430441343340143331410313411430344233130444433440143344410),
       (8, 0o114334410434144140423134340443334240133313410344413330144333410),
       (8, 0o143433410431414440331413330144441310143341410133144410144143310),
       (8, 0o134324410341134330343444430113331410333213130444343340144433410),
       (8, 0o433411440311441330134443110413441340343144130321443430141443210),
       (8, 0o141434310334144430413341340141344110133313410444431340134433410),
       (8, 0o144333310433344440131334310443333340144331410413433440234334120),
       (8, 0o234344320343443330314444430313433130144444110334443430133444310),
       (8, 0o231414320314413330143441110334444430133143310144144310133443410),
       (8, 0o113314410434343140124213310414434240133134110144424310143143410),
       (8, 0o433124440142133310443343440113312410313213130214333120143433110),
       (8, 0o332441430411433340133442110424141340133443210431344340143413310),
       (8, 0o241134120231123420131331310343411330344311430434233440113344310),
       (8, 0o144423310143343410132344410313343330141232110323433430133431210),
       (8, 0o314434130334141130141334310341144430311311430434431140411311340),
       (8, 0o341443130343411430413311440133443110344443330113133410311144130),
       (8, 0o411124240133434110434211340411313340314244130434321140124134310),
       (8, 0o422411340143134210222132420433343240413112340411313140434333140),
       (8, 0o324411430333414230243344320212143420143143110431132440144413310),
       (8, 0o244121320212113420344134130143412410341214430331113430433341340),
       (8, 0o341433230123441410134321210214443320141344110123434410321241230),
       (8, 0o412434140142334110314342430134342110312334330414334140114432110),
       (8, 0o114332410231132120343344330414331440413313140212334120142433110),
       (8, 0o143114310242312420423343440443112240331133430434133340132411310),
       (8, 0o413121240443431140342343430134313410143242310311334430121433110),
       (8, 0o413413440413112140432343140344343330141112410243134420142431410),
       (8, 0o412433440143343110124432410412143240141334110143442410343311430),
       (8, 0o143324410144132410344333430114434410231214120114334310242341120),
       (8, 0o413134340343431130421433440113413210321341130324343230131341210),
       (8, 0o311312430341214130343441430423331440133123210312143330244433120),
       (8, 0o431243340332143330134441310134222310113414310333444130133423310),
       (8, 0o312413430413143140132342110432143340341112330323432430143411210)])
    (CycleCode.dead_cons dead304 <|
      CycleCode.dead_cons dead482 <|
      CycleCode.dead_cons dead537 <|
      CycleCode.dead_cons dead656 <|
      CycleCode.dead_cons dead717 <|
      CycleCode.dead_cons dead817 <|
      CycleCode.dead_cons dead982 <|
      CycleCode.dead_cons dead1037 <|
      CycleCode.dead_cons dead1061 <|
      CycleCode.dead_cons dead1144 <|
      CycleCode.dead_cons dead1164 <|
      CycleCode.dead_cons dead1226 <|
      CycleCode.dead_cons dead1231 <|
      CycleCode.dead_cons dead1252 <|
      CycleCode.dead_cons dead1320 <|
      CycleCode.dead_cons dead1350 <|
      CycleCode.dead_cons dead1375 <|
      CycleCode.dead_cons dead1396 <|
      CycleCode.dead_cons dead1402 <|
      CycleCode.dead_cons dead1463 <|
      CycleCode.dead_cons dead1528 <|
      CycleCode.dead_cons dead1549 <|
      CycleCode.dead_cons dead1596 <|
      CycleCode.dead_cons dead1612 <|
      CycleCode.dead_cons dead1672 <|
      CycleCode.dead_cons dead1732 <|
      CycleCode.dead_cons dead1848 <|
      CycleCode.dead_cons dead1861 <|
      CycleCode.dead_cons dead1864 <|
      CycleCode.dead_cons dead1869 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1908 <|
      CycleCode.dead_cons dead1925 <|
      CycleCode.dead_cons dead1930 <|
      CycleCode.dead_cons dead1932 <|
      CycleCode.dead_cons dead1959 <|
      CycleCode.dead_cons dead1966 <|
      CycleCode.dead_cons dead2038 <|
      CycleCode.dead_cons dead2063 <|
      CycleCode.dead_cons dead2068 <|
      CycleCode.dead_cons dead2070 <|
      CycleCode.dead_cons dead2091 <|
      CycleCode.dead_cons dead2135 <|
      CycleCode.dead_cons dead2160 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2177 <|
      CycleCode.dead_cons dead2188 <|
      CycleCode.dead_cons dead2199 <|
      CycleCode.dead_cons dead2209 <|
      CycleCode.dead_cons dead2210 <|
      CycleCode.dead_cons dead2213 <|
      CycleCode.dead_cons dead2218 <|
      CycleCode.dead_cons dead2219 <|
      CycleCode.dead_cons dead2220 <|
      CycleCode.dead_cons dead2222 <|
      CycleCode.dead_cons dead2223 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
