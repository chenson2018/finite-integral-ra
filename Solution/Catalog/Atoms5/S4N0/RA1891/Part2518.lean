/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part212
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part226
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part303
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part377
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part432
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part640
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part651
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part673
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part687
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part761
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part790
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part980
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part984
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1069
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1087
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1100
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1202
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1219
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1229
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1294
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1415
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1420
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1426
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1458
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1470
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1493
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1494
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1591
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1687
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1695
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1702
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1784
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1957
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2000
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2268
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2313
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2375
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2421
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2437
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2465
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2501
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2518
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2518. -/
def lemmas2518 : List CycleCode.ChunkLemma :=
  [⟨8, 0o331144430113344310424341140434113240431434340334434330144411310, 0, 1, 3, 4,
    [0x00200065810, 0x01100001382, 0x11100527081, 0x20245276810, 0x30376158230, 0x40200065810],
    [0, 0, 1, 2, 0, 0, 3, 2, 0, 0, 4, 5]⟩,
   ⟨8, 0o134333410141242310344134430343131430144324410433413440142314310, 0, 1, 3, 3,
    [0x01400082710, 0x50658612073, 0x60782403715, 0x10000573468, 0x70424380175], [0, 1, 2, 0, 3,
    0, 0, 0, 4, 0, 0]⟩,
   ⟨8, 0o114343310313214130143334110133433410344423330443133440134344410, 0, 1, 3, 4,
    [0x01300058410, 0x40200034810, 0x00100010683, 0x00200034810, 0x11500853140, 0x81782547301,
    0x90648235710, 0xa1575842310], [0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 4, 4, 0, 0, 5, 6, 5, 7, 3]⟩,
   ⟨8, 0o314314430314144130144344110433134440133114310124433310144413210, 0, 1, 3, 4,
    [0x00200075810, 0x01100001483, 0xb1461785320, 0x11100536081, 0x40300038254, 0xc1010567438],
    [0, 1, 1, 1, 1, 2, 0, 3, 4, 4, 0, 5, 0]⟩,
   ⟨8, 0o114434310431344140431134340343341330121331410444413240134331410, 0, 1, 4, 3,
    [0x01100010584, 0x40300068710, 0x00300068710, 0x11100742180, 0xd0343068715, 0xc1001726548],
    [0, 0, 0, 1, 2, 3, 4, 5, 2, 0, 2, 2]⟩,
   ⟨8, 0o411134440434433140331431330444414340231341420334344330143341310, 0, 1, 4, 3,
    [0x01200025810, 0x41200025810, 0x00100037086, 0x00300078510, 0x10100546081, 0xa0547856210,
    0x91658627410, 0x10500872150, 0x80786754201], [0, 0, 1, 1, 0, 0, 0, 2, 3, 2, 4, 5, 6, 7, 8, 4,
    5, 2, 2, 2, 2, 3, 2]⟩,
   ⟨8, 0o334124430413144340442334140143113410234212420124433310144314210, 0, 1, 3, 4,
    [0x00200073810, 0x01100001485, 0x11100356081, 0x40200073810, 0xe1510826543, 0xc1010367458,
    0xf1454083612], [0, 1, 0, 2, 3, 4, 0, 0, 5, 0, 1, 2, 1, 1, 3, 6]⟩,
   ⟨8, 0o131134410432131340414331340234312120121314310444334240141331410, 0, 1, 4, 3,
    [0x11100452180, 0x101012607548, 0x40300078410, 0x111462581047, 0x120426487510, 0x130175460182,
    0x00300078410, 0x140628765410, 0x00100062085], [0, 0, 1, 2, 3, 2, 4, 2, 5, 6, 7, 0, 1, 2, 3,
    2, 5, 8]⟩,
   ⟨8, 0o442133340314433430231442120211214320143341110443341440133423410, 0, 1, 4, 3,
    [0x00300028310, 0x10100356081, 0x10500827130, 0x01200073810, 0xa0552836710, 0x41200073810,
    0x91638672510, 0x80786235701], [0, 0, 1, 2, 1, 3, 3, 4, 3, 5, 6, 5, 7, 5, 6]⟩,
   ⟨8, 0o113423410413312140334443130414443340433234140313144330142443110, 0, 1, 3, 4,
    [0x00200057810, 0x01400085364, 0x01100001283, 0x11100734081, 0x151207150824], [0, 0, 1, 2, 0,
    3, 4, 0, 1]⟩,
   ⟨8, 0o212312120143334110414332440133333110113134310442333140114333410, 0, 1, 3, 4,
    [0x01300058610, 0x10100624180, 0x160784526310, 0x41300058610, 0x171443286510, 0x181356418230,
    0x190245261830, 0x1a0101256384, 0x1b1070216548], [0, 1, 2, 0, 3, 1, 4, 5, 5, 3, 6, 6, 7, 8]⟩,
   ⟨8, 0o143343310312434430133443110414132340114443110333344130134414310, 0, 1, 3, 4,
    [0x10100652180, 0x01300078610, 0x150206071832, 0x00100010385, 0x41300078610, 0x1c1016705328,
    0x1d1071536028], [0, 1, 2, 3, 4, 3, 3, 3, 5, 4, 6, 1, 1, 1]⟩,
   ⟨8, 0o431443340121214310143441210433441440333423330443143340134443410, 0, 1, 3, 4,
    [0x10100423180, 0x01300078410, 0x40200054810, 0x1e0201372854, 0x00200054810, 0x41300078410],
    [0, 1, 2, 1, 3, 4, 5, 1, 1, 1]⟩,
   ⟨8, 0o131242110144313310414331440134324110433434340442134340113333410, 0, 1, 4, 3,
    [0x01200034810, 0x11100452180, 0x1f1114607382, 0x200648563721, 0x211100015382, 0x221060431728,
    0x231070413628], [0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o333112430414233340434333140113414310444124140132333410143344310, 0, 1, 3, 4,
    [0x01300068410, 0x40200034810, 0x00200034810, 0x01100037485, 0x41300068410, 0x240043672058,
    0x11500863140, 0x40100024185, 0x250130146785, 0x261040276358], [0, 1, 0, 2, 2, 0, 3, 0, 4, 5,
    0, 1, 0, 2, 2, 0, 1, 2, 2, 6, 6, 0, 0, 7, 3, 4, 4, 8, 9]⟩,
   ⟨8, 0o113334210434144140421333340443334240133311410434433340124333310, 0, 1, 4, 3,
    [0x11500836021, 0x01200032810, 0x01200052810, 0x40300068210, 0x271540856127, 0x01100067284,
    0x00300068210, 0x41200032810, 0x41200052810, 0x250161023784, 0x261021573648], [0, 0, 1, 1, 1,
    1, 1, 1, 1, 2, 2, 3, 4, 5, 6, 7, 6, 7, 7, 6, 8, 6, 9, 10]⟩,
   ⟨8, 0o143124410143243410431333440313313330341221130414433440143331110, 0, 1, 4, 3,
    [0x01200056810, 0x11500857061, 0x280783740156, 0x40300078610, 0x01100073684, 0x00300078610],
    [0, 1, 2, 0, 0, 0, 1, 3, 4, 0, 0, 5, 5, 5, 5]⟩,
   ⟨8, 0o331132430434433340131341310344414330144341410132334410143444310, 0, 1, 3, 4,
    [0x00200045810, 0x40200045810, 0x11100563081, 0x01100047586, 0x290367318045], [0, 1, 0, 2, 3,
    4, 0]⟩,
   ⟨8, 0o314414330343344130342414430311343430434132140434441340134134310, 0, 1, 3, 3,
    [0x41400082310, 0x01100057086, 0x2a1176125083, 0x2b1140652183, 0x2c0530864521, 0x41400087310,
    0x10100634580, 0x2d0784253016, 0x2e0147650183, 0x2f1025610438, 0x301050126438, 0x01100014083],
    [0, 0, 1, 0, 2, 3, 4, 5, 6, 5, 7, 5, 8, 9, 10, 11, 11]⟩]

/-- The networks of the lemmas of part 2518 are well formed and occur in no representation. -/
theorem dead2518 : ∀ p ∈ lemmas2518.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas212.map (fun l => (l.n, l.code)),
       lemmas226.map (fun l => (l.n, l.code)),
       lemmas303.map (fun l => (l.n, l.code)),
       lemmas377.map (fun l => (l.n, l.code)),
       lemmas432.map (fun l => (l.n, l.code)),
       lemmas640.map (fun l => (l.n, l.code)),
       lemmas651.map (fun l => (l.n, l.code)),
       lemmas673.map (fun l => (l.n, l.code)),
       lemmas687.map (fun l => (l.n, l.code)),
       lemmas761.map (fun l => (l.n, l.code)),
       lemmas790.map (fun l => (l.n, l.code)),
       lemmas980.map (fun l => (l.n, l.code)),
       lemmas984.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1069.map (fun l => (l.n, l.code)),
       lemmas1087.map (fun l => (l.n, l.code)),
       lemmas1100.map (fun l => (l.n, l.code)),
       lemmas1202.map (fun l => (l.n, l.code)),
       lemmas1219.map (fun l => (l.n, l.code)),
       lemmas1229.map (fun l => (l.n, l.code)),
       lemmas1294.map (fun l => (l.n, l.code)),
       lemmas1415.map (fun l => (l.n, l.code)),
       lemmas1420.map (fun l => (l.n, l.code)),
       lemmas1426.map (fun l => (l.n, l.code)),
       lemmas1458.map (fun l => (l.n, l.code)),
       lemmas1470.map (fun l => (l.n, l.code)),
       lemmas1493.map (fun l => (l.n, l.code)),
       lemmas1494.map (fun l => (l.n, l.code)),
       lemmas1576.map (fun l => (l.n, l.code)),
       lemmas1591.map (fun l => (l.n, l.code)),
       lemmas1687.map (fun l => (l.n, l.code)),
       lemmas1695.map (fun l => (l.n, l.code)),
       lemmas1702.map (fun l => (l.n, l.code)),
       lemmas1784.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1957.map (fun l => (l.n, l.code)),
       lemmas2000.map (fun l => (l.n, l.code)),
       lemmas2268.map (fun l => (l.n, l.code)),
       lemmas2313.map (fun l => (l.n, l.code)),
       lemmas2375.map (fun l => (l.n, l.code)),
       lemmas2421.map (fun l => (l.n, l.code)),
       lemmas2437.map (fun l => (l.n, l.code)),
       lemmas2465.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2501.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code))])
    (refs :=
      [(34, 5), (45, 0), (28, 19), (6, 15), (43, 0), (39, 6), (21, 6), (30, 31), (23, 9),
       (20, 18), (20, 17), (27, 15), (2, 16), (0, 14), (22, 20), (32, 20), (37, 14), (23, 7),
       (5, 16), (38, 27), (16, 23), (44, 13), (31, 31), (17, 13), (26, 28), (26, 29), (36, 19),
       (15, 8), (33, 1), (10, 1), (4, 20), (7, 17), (3, 13), (13, 16), (19, 3), (14, 22),
       (29, 28), (9, 31), (12, 7), (35, 7), (24, 7), (25, 3), (11, 26), (41, 10), (42, 18),
       (40, 29), (18, 4), (8, 8), (1, 21)])
    (imports :=
      [(5, 0o114400010434000140430004340100044310),
       (6, 0o343140030341400430313003430410011140300443130),
       (8, 0o431124140431434340431331340314411330344241130434334440114344310),
       (8, 0o343141430413334440343313130442413440143433410431332440144143310),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o111433410331343130422111340413441240331332130443413340343141430),
       (8, 0o113343410431344140134333310441331340344434430333431430144334310),
       (8, 0o411343440311343130444341140334131430143434310313434430343413130),
       (8, 0o134344310443433340113444410313433130444443140334343430133444310),
       (8, 0o331143430134143310334441330434414340133414310333444330143443310),
       (8, 0o113344410314344130314343130414334140433434140334434330144433310),
       (8, 0o341431330334411430414131340132444110333344330141112310231343420),
       (8, 0o143344310333144430411333340413133140344411130334433430134314310),
       (8, 0o333143430113423310443133140314413430334443130413214340143344110),
       (8, 0o131344410423413340211341220123233110314441230334133130143424310),
       (8, 0o341334230131143410433121340413431340442313140314413430123242110),
       (8, 0o341343430134341410113421310344334130414433440333444130141234310),
       (8, 0o132414110313344330144342110434443440133134310434434340114443310),
       (8, 0o131344410341431330314431430313431130344444130334343430141344310),
       (8, 0o311443330443344140334331430132143310144434310343432430134314410),
       (8, 0o131434410341434330131441410433141340433341340434343340144413310),
       (7, 0o413324040313430130343403130413033440310243130104343110),
       (8, 0o141324310434133440411331340314434130334211130134334310133344310),
       (8, 0o141334410134114410143331310333434430143313310444133440144343410),
       (8, 0o134331410341443330414144440331131130424344340131411210443414340),
       (8, 0o434311340413413340343144130313433430411143140431113140333441330),
       (8, 0o143433310433143440431333340114443310344311130413434440133344110),
       (8, 0o112212310313444130343442130444323440133143410332444330134433310),
       (8, 0o441314340134231410434331340334434330444124340134334410131344310),
       (8, 0o434143340314143330443444140231314420333413330443441340133433410),
       (8, 0o133434410334443330431443340443144340133341410334443330143413310),
       (8, 0o311244330341144130413441440143321110213413420334443130134433310),
       (8, 0o344113430134213410113434310413114140243123120423143440443313240),
       (6, 0o144330010444300440133004410330034330100333310),
       (8, 0o433114440441133340131433410423311340234111220314343330143334110),
       (8, 0o112213210414433140313432130413424140333143130443343340123343410),
       (8, 0o113144410414433140323443130143414210341443430334343430143441310),
       (8, 0o441413340143433410332431430134443310344142330133344410133344310),
       (8, 0o314113330434344140123334310414314240333133130443434340134333410),
       (8, 0o413443440343142130344413430341143430311414430333441130442111340),
       (8, 0o131434310131433310344411330334441430133344310344344330133143410),
       (8, 0o343133430124413410414333240414314140334344130443134340143334410),
       (8, 0o431143340344314330331441430243314320113431410433143140134433310),
       (8, 0o434111440314143330443444140231314420333113330441441340143433410),
       (8, 0o413344340343131130411433440433433140311411330244343120431341440),
       (8, 0o144133310133314410243434320414313440433333140143144310434333440),
       (8, 0o443311340313444430344433130144433410134144410331444330134344310),
       (8, 0o243413320431431440333413330114441310434143140423344340131144210),
       (8, 0o132443110143434310331442430413343340343441130423343440114433210)])
    (CycleCode.dead_cons dead212 <|
      CycleCode.dead_cons dead226 <|
      CycleCode.dead_cons dead303 <|
      CycleCode.dead_cons dead377 <|
      CycleCode.dead_cons dead432 <|
      CycleCode.dead_cons dead640 <|
      CycleCode.dead_cons dead651 <|
      CycleCode.dead_cons dead673 <|
      CycleCode.dead_cons dead687 <|
      CycleCode.dead_cons dead761 <|
      CycleCode.dead_cons dead790 <|
      CycleCode.dead_cons dead980 <|
      CycleCode.dead_cons dead984 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1069 <|
      CycleCode.dead_cons dead1087 <|
      CycleCode.dead_cons dead1100 <|
      CycleCode.dead_cons dead1202 <|
      CycleCode.dead_cons dead1219 <|
      CycleCode.dead_cons dead1229 <|
      CycleCode.dead_cons dead1294 <|
      CycleCode.dead_cons dead1415 <|
      CycleCode.dead_cons dead1420 <|
      CycleCode.dead_cons dead1426 <|
      CycleCode.dead_cons dead1458 <|
      CycleCode.dead_cons dead1470 <|
      CycleCode.dead_cons dead1493 <|
      CycleCode.dead_cons dead1494 <|
      CycleCode.dead_cons dead1576 <|
      CycleCode.dead_cons dead1591 <|
      CycleCode.dead_cons dead1687 <|
      CycleCode.dead_cons dead1695 <|
      CycleCode.dead_cons dead1702 <|
      CycleCode.dead_cons dead1784 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1957 <|
      CycleCode.dead_cons dead2000 <|
      CycleCode.dead_cons dead2268 <|
      CycleCode.dead_cons dead2313 <|
      CycleCode.dead_cons dead2375 <|
      CycleCode.dead_cons dead2421 <|
      CycleCode.dead_cons dead2437 <|
      CycleCode.dead_cons dead2465 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2501 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
