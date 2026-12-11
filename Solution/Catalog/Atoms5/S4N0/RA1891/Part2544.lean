/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part590
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part639
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part956
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part958
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1049
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1067
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1124
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1193
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1356
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1517
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1700
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1706
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1734
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1761
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1853
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1871
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1941
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1942
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1991
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2038
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2097
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2192
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2199
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2201
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2211
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2241
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2287
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2288
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2298
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2300
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2307
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2310
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2334
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2338
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2343
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2363
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2365
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2387
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2389
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2396
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2407
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2415
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2418
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2424
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2426
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2428
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2451
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2452
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2460
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2499
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2505
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2519
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2529
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2538
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2541
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2542
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2543
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2544
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2544. -/
def lemmas2544 : List CycleCode.ChunkLemma :=
  [⟨8, 0o134114110114443310433434140443314340234143420344443330113334410, 0, 1, 4, 4,
    [0x00400082510, 0x11786541032, 0x20400082610, 0x31107541682, 0x00400083510, 0x40364108532,
    0x51784615032, 0x50648506132], [0, 0, 1, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 5, 5, 5,
    6, 6, 7, 7, 7]⟩,
   ⟨8, 0o114443310214343120243134120133344410133433310143413310433333440, 0, 1, 4, 3,
    [0x60608751264, 0x71780725164, 0x80160412387], [0, 1, 2]⟩,
   ⟨8, 0o433432440411343340134333110411341340321334130342431230143331410, 0, 1, 4, 4,
    [0x90253012846, 0xa0062534078, 0x01100045687, 0xb0076520148, 0xc1638705124, 0xd1360128754,
    0x00400082610, 0xe1678360154, 0xf0100572386, 0x100300038745, 0x110668457203, 0x120056420378,
    0x130100024385, 0x141104231085, 0x151054120378], [0, 1, 2, 3, 4, 5, 6, 3, 6, 7, 6, 6, 8, 6, 6,
    9, 6, 2, 10, 11, 12, 12, 9, 13, 14]⟩,
   ⟨8, 0o434144340334314330441344340113314410311431130244133120434431440, 0, 1, 3, 1,
    [0x161628657103, 0x171352618703, 0x180668571203, 0x190374568230, 0x1a0350138762,
    0x1b0678256130, 0x1c0351628730, 0x1d1457286103, 0x1e0562851703, 0x1f1025463078,
    0x201026130578, 0x211536851702, 0x221668317502, 0x230002645378, 0x20200052830], [0, 1, 2, 3,
    4, 5, 4, 6, 7, 8, 9, 10, 11, 12, 6, 11, 6, 7, 8, 13, 10, 14, 14, 14]⟩,
   ⟨8, 0o331342430134334310343211330441334440311433430132321110444131340, 0, 1, 4, 1,
    [0x241323748605, 0x251783450627, 0x260134062587, 0x270537821450, 0x280460582347,
    0x290517824350, 0x2a1443780156, 0x2b1030654278], [0, 1, 2, 3, 4, 5, 6, 5, 7]⟩,
   ⟨8, 0o334344130141342310324434430313431230143434110114443410412343140, 0, 1, 1, 3,
    [0x1a0351028476, 0x1b0648657021, 0x2c0785420617, 0x1c0350768421, 0x1d1454687012,
    0x2d0026317548, 0x211527850416, 0x221678204516, 0x1e0576850412, 0x201067021548,
    0x180678540612, 0x2e1116573284, 0x2f0447386512, 0x161668754012, 0x300456382471,
    0x171356708412, 0x20200056821], [0, 1, 0, 0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 4, 10, 11, 8, 12, 9,
    3, 4, 13, 14, 6, 7, 15, 16, 16]⟩,
   ⟨8, 0o414341340111324110334344130412331340144434110131232410134434310, 0, 1, 2, 4,
    [0x311103657482, 0x320070365428, 0x331334578201, 0x341052064378, 0x351330758412,
    0x361173426580, 0x370532875401, 0x380105264387, 0x391556843071, 0x3a1474580123,
    0x3b0400482357, 0x3c0450487132], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 10, 11]⟩,
   ⟨8, 0o114412310344433130434144440314344330144144110312314430133434110, 0, 1, 4, 3,
    [0x3d1251467832, 0x3e0781456732, 0xf1100463180, 0x121535840167, 0x3f0638462701,
    0x400346728135, 0x410146071283, 0x420374618532, 0x431247610832, 0x440346518732,
    0x451061243058, 0x460780461523, 0x00300058142, 0x00100024086, 0x471678632401, 0x101300518624,
    0x20100023086], [0, 1, 2, 3, 2, 4, 5, 6, 6, 7, 8, 9, 10, 11, 2, 2, 2, 12, 13, 14, 14, 15, 16,
    16, 16, 16]⟩,
   ⟨8, 0o342344330131134410433342340314331330444413140134334410134434310, 0, 1, 3, 3,
    [0x01400087510, 0x480030156248, 0x51638506174, 0x50783615074, 0x01400084510, 0x40658013674,
    0x21100012085, 0x00100021687, 0x20100021483, 0x21400084610], [0, 1, 0, 2, 0, 3, 4, 4, 0, 5, 4,
    4, 0, 3, 6, 7, 8, 6, 9, 7, 6]⟩]

/-- The networks of the lemmas of part 2544 are well formed and occur in no representation. -/
theorem dead2544 : ∀ p ∈ lemmas2544.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas590.map (fun l => (l.n, l.code)),
       lemmas639.map (fun l => (l.n, l.code)),
       lemmas956.map (fun l => (l.n, l.code)),
       lemmas958.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1049.map (fun l => (l.n, l.code)),
       lemmas1067.map (fun l => (l.n, l.code)),
       lemmas1124.map (fun l => (l.n, l.code)),
       lemmas1193.map (fun l => (l.n, l.code)),
       lemmas1356.map (fun l => (l.n, l.code)),
       lemmas1517.map (fun l => (l.n, l.code)),
       lemmas1700.map (fun l => (l.n, l.code)),
       lemmas1706.map (fun l => (l.n, l.code)),
       lemmas1734.map (fun l => (l.n, l.code)),
       lemmas1761.map (fun l => (l.n, l.code)),
       lemmas1853.map (fun l => (l.n, l.code)),
       lemmas1871.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1941.map (fun l => (l.n, l.code)),
       lemmas1942.map (fun l => (l.n, l.code)),
       lemmas1991.map (fun l => (l.n, l.code)),
       lemmas2038.map (fun l => (l.n, l.code)),
       lemmas2097.map (fun l => (l.n, l.code)),
       lemmas2192.map (fun l => (l.n, l.code)),
       lemmas2199.map (fun l => (l.n, l.code)),
       lemmas2201.map (fun l => (l.n, l.code)),
       lemmas2211.map (fun l => (l.n, l.code)),
       lemmas2241.map (fun l => (l.n, l.code)),
       lemmas2287.map (fun l => (l.n, l.code)),
       lemmas2288.map (fun l => (l.n, l.code)),
       lemmas2298.map (fun l => (l.n, l.code)),
       lemmas2300.map (fun l => (l.n, l.code)),
       lemmas2307.map (fun l => (l.n, l.code)),
       lemmas2310.map (fun l => (l.n, l.code)),
       lemmas2334.map (fun l => (l.n, l.code)),
       lemmas2338.map (fun l => (l.n, l.code)),
       lemmas2343.map (fun l => (l.n, l.code)),
       lemmas2363.map (fun l => (l.n, l.code)),
       lemmas2365.map (fun l => (l.n, l.code)),
       lemmas2387.map (fun l => (l.n, l.code)),
       lemmas2389.map (fun l => (l.n, l.code)),
       lemmas2396.map (fun l => (l.n, l.code)),
       lemmas2407.map (fun l => (l.n, l.code)),
       lemmas2415.map (fun l => (l.n, l.code)),
       lemmas2418.map (fun l => (l.n, l.code)),
       lemmas2424.map (fun l => (l.n, l.code)),
       lemmas2426.map (fun l => (l.n, l.code)),
       lemmas2428.map (fun l => (l.n, l.code)),
       lemmas2451.map (fun l => (l.n, l.code)),
       lemmas2452.map (fun l => (l.n, l.code)),
       lemmas2460.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2499.map (fun l => (l.n, l.code)),
       lemmas2505.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2519.map (fun l => (l.n, l.code)),
       lemmas2529.map (fun l => (l.n, l.code)),
       lemmas2538.map (fun l => (l.n, l.code)),
       lemmas2540.map (fun l => (l.n, l.code)),
       lemmas2541.map (fun l => (l.n, l.code)),
       lemmas2542.map (fun l => (l.n, l.code)),
       lemmas2543.map (fun l => (l.n, l.code))])
    (refs :=
      [(51, 0), (12, 22), (17, 5), (11, 26), (1, 3), (61, 0), (49, 24), (61, 2), (37, 23),
       (45, 3), (13, 4), (61, 4), (59, 12), (48, 18), (18, 24), (54, 0), (4, 16), (8, 22),
       (43, 17), (58, 0), (53, 3), (6, 10), (27, 13), (28, 19), (24, 2), (25, 31), (61, 5),
       (40, 26), (33, 25), (20, 6), (32, 23), (9, 28), (29, 29), (15, 6), (52, 4), (7, 26),
       (23, 13), (26, 10), (44, 4), (61, 6), (36, 27), (34, 20), (2, 9), (31, 1), (19, 4),
       (10, 22), (10, 21), (57, 4), (5, 28), (41, 11), (41, 12), (21, 10), (30, 28), (47, 15),
       (35, 16), (61, 9), (0, 15), (3, 25), (39, 4), (56, 0), (22, 10), (60, 8), (59, 5),
       (16, 12), (61, 16), (42, 30), (59, 9), (46, 19), (59, 10), (55, 16), (50, 19), (14, 1),
       (38, 11)])
    (imports :=
      [(5, 0o114400010334000130430004340100044310),
       (8, 0o441331140113433410334441130443333340144344410331343430213434320),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o144143310433121440331444330413313340334411130433243340131434310),
       (8, 0o143314410331444430144333310434431440133144310334434330244343320),
       (8, 0o443134440143433410314333430314413130444344140334334430243344320),
       (8, 0o433443340133131310134143310132243310143414310333312430131423310),
       (8, 0o312444130434344140314132330414444140122434110344414230114342410),
       (8, 0o314344130344343130331444430133334310134431310144443310113434410),
       (8, 0o333411430123141310144333210341443430113114410331431130141343310),
       (8, 0o341134330431431440313331330414111140333343130444334340131313410),
       (8, 0o433423140433413340433113340431143340134243310143111310413114440),
       (8, 0o131424310134313310342441330413444440431232140414143340133441110),
       (8, 0o434433140133344310432414340143143310133332410443443340114113410),
       (8, 0o133324410243343320112433410433133140144232310414443440143314110),
       (6, 0o343140030341400430313003430410011140300443130),
       (6, 0o144330010444300440133004410330034330100333310),
       (8, 0o114433110411342140131344110343341330344331430433433440112434310),
       (8, 0o414333340133141110134344310433333340144314310423433440131434210),
       (6, 0o431430040133400310431001340430043340100341310),
       (7, 0o131441010443430340213401420134043110340443330401344440),
       (8, 0o143444310114344410412233140344444130133432410334424330134343310),
       (8, 0o141323410431144440431331340443331340341211430313433430144331110),
       (8, 0o144343310421334440143334210133131410344433330413333440134314110),
       (8, 0o434134440311133330331444130443111340241311420434343440143411310),
       (8, 0o434241340434113340331444330434424340133411310341144330133443410),
       (8, 0o434133140413344340114124110214313120143334110443414440314233430),
       (8, 0o143441310344123430132343410334444330144412310141234410133444410),
       (8, 0o331134430121414310334441230443411340133344410134143310144443310),
       (8, 0o411443340313341130342341130314443430133432110313434330131443110),
       (8, 0o343144430412443440112333110334412130441442340314434430143341110),
       (8, 0o114433310343344130414314440333343130114334310443433140134134410),
       (8, 0o424313340133433210134314310131433310344144330443331440233144420),
       (8, 0o343111430441334440311433430443111140332131430431343340344312330),
       (8, 0o331343430411343340113141110343231130443433440313413430343423130),
       (8, 0o443413340311344430334443130414441340433134140133444310134443310),
       (8, 0o433444440432313340114343310344442130133434410314134330143443110),
       (8, 0o233314420331344330444313340114431410343134130444434440344143430),
       (8, 0o414344340334331130431444340312334330334431130134342310131434310),
       (8, 0o343144130342134430313143430143312110124413410334313230114434310),
       (8, 0o411343340143134110234331420343133330344414430433333440134314310),
       (8, 0o211112420341334130334241430433311340433134340412323340144433110),
       (8, 0o314414430431133140132444310312241330313112130244342120143423410),
       (8, 0o133344410314433330144413110444334440314444430334344130143134310),
       (8, 0o412113440343143130144342410131413410241114320433431440443441340),
       (8, 0o311441330143144110432311440443343340344412430331433430134134310),
       (8, 0o333314430141433310423443440433331240144143310414343440143434110),
       (8, 0o432433140343344330312412430133343110143332310443443440114133410),
       (8, 0o124433410113434210413344140314343130141343110433334440444431340),
       (8, 0o333442430144321310131243410141344310323431430212221220141433110),
       (8, 0o334144230444332340134124410113414310341434130124313410122241210),
       (8, 0o344113330431142440113344310234111120223113320413434240132413110),
       (8, 0o331441330441132340343421430113241410331413130411343340132221110),
       (8, 0o344133130432414440123134310344312230132343410213114320114332110),
       (8, 0o433312440311413330114243110432431140123144310132122210243443320),
       (8, 0o123344410244131220211243420143134110343411430324323430141413210),
       (8, 0o434342340413311340311244130112433110424431140232122220231444320),
       (8, 0o114431410311332130112434110343241130343332430411343440142323110),
       (8, 0o311413430414213140334341130234144320143124310133134410143413310),
       (6, 0o114340010314300130144004110330034430100434310),
       (8, 0o431133440323143330142411210342313430134312410413442340143134110),
       (8, 0o134114310342434330333414430113312310431143140414343340134131110),
       (8, 0o342133130413243440444312140313413430144324110413433440113144110),
       (8, 0o134144410312343330414344140413312140113434110324433130143433210),
       (8, 0o441343440144343410132411410231434320311432330413441140343141130),
       (8, 0o434414340313414330311444130213443120334141130214143320134444110),
       (8, 0o412314140441431140313442430314331130132143110344344330111432410),
       (8, 0o333414130124431310443333240143444410331143430424333340111341210),
       (8, 0o444143140331144430121344310324311230332411230413434340114432110),
       (8, 0o433344140433114340111323310443333140344411430334133430114234310),
       (8, 0o441322340331414430444131340334431430134244310432114340134344310),
       (8, 0o413134240113334110333443130143313310114333410434343140124434310),
       (8, 0o443143140144333410331433430134114310134431310113344310413314140)])
    (CycleCode.dead_cons dead590 <|
      CycleCode.dead_cons dead639 <|
      CycleCode.dead_cons dead956 <|
      CycleCode.dead_cons dead958 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1049 <|
      CycleCode.dead_cons dead1067 <|
      CycleCode.dead_cons dead1124 <|
      CycleCode.dead_cons dead1193 <|
      CycleCode.dead_cons dead1356 <|
      CycleCode.dead_cons dead1517 <|
      CycleCode.dead_cons dead1700 <|
      CycleCode.dead_cons dead1706 <|
      CycleCode.dead_cons dead1734 <|
      CycleCode.dead_cons dead1761 <|
      CycleCode.dead_cons dead1853 <|
      CycleCode.dead_cons dead1871 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1941 <|
      CycleCode.dead_cons dead1942 <|
      CycleCode.dead_cons dead1991 <|
      CycleCode.dead_cons dead2038 <|
      CycleCode.dead_cons dead2097 <|
      CycleCode.dead_cons dead2192 <|
      CycleCode.dead_cons dead2199 <|
      CycleCode.dead_cons dead2201 <|
      CycleCode.dead_cons dead2211 <|
      CycleCode.dead_cons dead2241 <|
      CycleCode.dead_cons dead2287 <|
      CycleCode.dead_cons dead2288 <|
      CycleCode.dead_cons dead2298 <|
      CycleCode.dead_cons dead2300 <|
      CycleCode.dead_cons dead2307 <|
      CycleCode.dead_cons dead2310 <|
      CycleCode.dead_cons dead2334 <|
      CycleCode.dead_cons dead2338 <|
      CycleCode.dead_cons dead2343 <|
      CycleCode.dead_cons dead2363 <|
      CycleCode.dead_cons dead2365 <|
      CycleCode.dead_cons dead2387 <|
      CycleCode.dead_cons dead2389 <|
      CycleCode.dead_cons dead2396 <|
      CycleCode.dead_cons dead2407 <|
      CycleCode.dead_cons dead2415 <|
      CycleCode.dead_cons dead2418 <|
      CycleCode.dead_cons dead2424 <|
      CycleCode.dead_cons dead2426 <|
      CycleCode.dead_cons dead2428 <|
      CycleCode.dead_cons dead2451 <|
      CycleCode.dead_cons dead2452 <|
      CycleCode.dead_cons dead2460 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2499 <|
      CycleCode.dead_cons dead2505 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2519 <|
      CycleCode.dead_cons dead2529 <|
      CycleCode.dead_cons dead2538 <|
      CycleCode.dead_cons dead2540 <|
      CycleCode.dead_cons dead2541 <|
      CycleCode.dead_cons dead2542 <|
      CycleCode.dead_cons dead2543 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
