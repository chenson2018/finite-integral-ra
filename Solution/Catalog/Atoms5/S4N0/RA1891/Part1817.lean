/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part18
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part66
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part73
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part74
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part114
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part139
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part157
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part169
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part202
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part242
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part260
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part263
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part285
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part344
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part442
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part474
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part522
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part542
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part689
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part715
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part828
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1003
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1014
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1033
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1048
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1051
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1058
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1063
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1073
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1078
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1120
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1179
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1199
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1276
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1284
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1312
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1331
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1388
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1431
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1457
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1459
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1460
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1461
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1466
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1474
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1551
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1590
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1597
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1621
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1691
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1751
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1770
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1771
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1816
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1817
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1817. -/
def lemmas1817 : List CycleCode.ChunkLemma :=
  [⟨8, 0o313344430114344110433413140441434340131433410334441330244141320, 0, 1, 4, 2,
    [0x00427386405, 0x11054320718, 0x20146527381, 0x30104527381, 0x40175243081, 0x50157043281,
    0x61432587014, 0x71047015328, 0x81376138524, 0x90030475128, 0xa0421084375, 0xb1105346287,
    0xc0072540318, 0xd0030417528], [0, 1, 2, 3, 4, 5, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
   ⟨8, 0o114243310313444130443434140131423410433443340313441330134343110, 0, 1, 4, 2,
    [0xb1100541782, 0xe1457384602, 0xf1212650874, 0x100261402875], [0, 0, 1, 2, 0, 0, 3]⟩,
   ⟨8, 0o444123340134113410132444310441414340143212410223141420133443210, 0, 1, 4, 2,
    [0xb0106701385], [0, 0, 0]⟩,
   ⟨8, 0o413341340314143130214443120244434120414414440331444130133444310, 0, 1, 4, 2,
    [0xb0107201685], [0, 0]⟩,
   ⟨8, 0o411322440133443110413431340441433140331243430112441310443341140, 0, 1, 3, 3,
    [0x111232401856, 0xb0608502674, 0x121500853641, 0x131423481056, 0x140306528314,
    0x151435480612, 0x161426081453, 0x170648063521, 0x181464185720, 0x190648210635,
    0x1a0106413582, 0x1b0354678321, 0x1c1436584021, 0x1d1668053421, 0x1e0504836512,
    0x1f1356438012, 0x201784356012, 0x211246035812, 0x221061230458, 0x230786745102,
    0x241546805321, 0x250783402156, 0x120200635821, 0x261364178502], [0, 1, 2, 2, 3, 3, 4, 5, 6,
    1, 7, 8, 9, 10, 10, 11, 12, 2, 2, 13, 13, 14, 15, 16, 17, 18, 19, 20, 21, 21, 22, 23]⟩,
   ⟨8, 0o434143140121241310431444240431311340144421310443441440311434430, 0, 1, 4, 3,
    [0xb0608014765, 0x270301738425, 0x281317308425], [0, 1, 2, 0]⟩,
   ⟨8, 0o333441430414431340131133110144344310142441410331314430141332310, 0, 1, 2, 3,
    [0x291514837260, 0x2a0781324760, 0xb1307628401, 0x2b1471586043, 0x2c1523861740,
    0x2d0123064187], [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o314343430434143140114334310324134130314414230413434140143314110, 0, 1, 2, 3,
    [0x2e0236210875, 0x2f1276120835, 0x300010325768, 0xb0306178302], [0, 1, 2, 1, 2, 3, 3]⟩,
   ⟨8, 0o334413430113344310411444140311343130241131120443441440344431430, 0, 1, 3, 4,
    [0xb0608403127, 0x311305768341], [0, 1]⟩,
   ⟨8, 0o314444330441331140121434410333441230123431310144343210331343430, 0, 1, 4, 4,
    [0x121200745860, 0xb1007645038, 0x320521874506, 0x331516824057], [0, 1, 2, 3]⟩,
   ⟨8, 0o214433120212223120433424140141442310132323410433241340113242310, 0, 1, 4, 4,
    [0xb0201270834, 0x341456384170], [0, 1]⟩,
   ⟨8, 0o134114310222312320341344230321412430343131230324131430132443210, 0, 1, 4, 4,
    [0x351524873510, 0xb1608714325], [0, 0, 1]⟩,
   ⟨8, 0o341134130314434430244131120413314440133344110334313330414333340, 0, 1, 3, 4,
    [0xb1608715046], [0]⟩,
   ⟨8, 0o134324310231313320342414330123431410134232210224143320133144210, 0, 1, 4, 4,
    [0x361150742186, 0x371007251468, 0x381150136784, 0xb1608305467, 0x390106312487,
    0x3a1025310478], [0, 1, 2, 3, 4, 2, 5, 5]⟩,
   ⟨8, 0o321144330133414210134431310443313340344444430314143430134334110, 0, 1, 4, 2,
    [0x3b1526853701, 0xb0302638510, 0x3c1345638710, 0x3d0006251438, 0x3e0678346520], [0, 1, 0, 2,
    2, 3, 4]⟩,
   ⟨8, 0o312413130113244110414432140433343140134124310143443310114334410, 0, 1, 2, 3,
    [0x3f1530871256, 0x400040176238, 0xb0203412865], [0, 1, 2]⟩,
   ⟨8, 0o344414330413431440331344130122343310114141210434332140131434310, 0, 1, 4, 4,
    [0x121200752860, 0xb1007652048, 0x410223175860, 0x421161704385], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 1817 are well formed and occur in no representation. -/
theorem dead1817 : ∀ p ∈ lemmas1817.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas18.map (fun l => (l.n, l.code)),
       lemmas66.map (fun l => (l.n, l.code)),
       lemmas73.map (fun l => (l.n, l.code)),
       lemmas74.map (fun l => (l.n, l.code)),
       lemmas114.map (fun l => (l.n, l.code)),
       lemmas139.map (fun l => (l.n, l.code)),
       lemmas157.map (fun l => (l.n, l.code)),
       lemmas169.map (fun l => (l.n, l.code)),
       lemmas202.map (fun l => (l.n, l.code)),
       lemmas242.map (fun l => (l.n, l.code)),
       lemmas260.map (fun l => (l.n, l.code)),
       lemmas263.map (fun l => (l.n, l.code)),
       lemmas285.map (fun l => (l.n, l.code)),
       lemmas344.map (fun l => (l.n, l.code)),
       lemmas442.map (fun l => (l.n, l.code)),
       lemmas474.map (fun l => (l.n, l.code)),
       lemmas522.map (fun l => (l.n, l.code)),
       lemmas542.map (fun l => (l.n, l.code)),
       lemmas689.map (fun l => (l.n, l.code)),
       lemmas715.map (fun l => (l.n, l.code)),
       lemmas828.map (fun l => (l.n, l.code)),
       lemmas1003.map (fun l => (l.n, l.code)),
       lemmas1014.map (fun l => (l.n, l.code)),
       lemmas1033.map (fun l => (l.n, l.code)),
       lemmas1048.map (fun l => (l.n, l.code)),
       lemmas1051.map (fun l => (l.n, l.code)),
       lemmas1058.map (fun l => (l.n, l.code)),
       lemmas1063.map (fun l => (l.n, l.code)),
       lemmas1073.map (fun l => (l.n, l.code)),
       lemmas1078.map (fun l => (l.n, l.code)),
       lemmas1120.map (fun l => (l.n, l.code)),
       lemmas1179.map (fun l => (l.n, l.code)),
       lemmas1199.map (fun l => (l.n, l.code)),
       lemmas1276.map (fun l => (l.n, l.code)),
       lemmas1284.map (fun l => (l.n, l.code)),
       lemmas1312.map (fun l => (l.n, l.code)),
       lemmas1331.map (fun l => (l.n, l.code)),
       lemmas1388.map (fun l => (l.n, l.code)),
       lemmas1431.map (fun l => (l.n, l.code)),
       lemmas1457.map (fun l => (l.n, l.code)),
       lemmas1459.map (fun l => (l.n, l.code)),
       lemmas1460.map (fun l => (l.n, l.code)),
       lemmas1461.map (fun l => (l.n, l.code)),
       lemmas1466.map (fun l => (l.n, l.code)),
       lemmas1474.map (fun l => (l.n, l.code)),
       lemmas1551.map (fun l => (l.n, l.code)),
       lemmas1590.map (fun l => (l.n, l.code)),
       lemmas1597.map (fun l => (l.n, l.code)),
       lemmas1621.map (fun l => (l.n, l.code)),
       lemmas1691.map (fun l => (l.n, l.code)),
       lemmas1751.map (fun l => (l.n, l.code)),
       lemmas1770.map (fun l => (l.n, l.code)),
       lemmas1771.map (fun l => (l.n, l.code)),
       lemmas1816.map (fun l => (l.n, l.code))])
    (refs :=
      [(7, 22), (27, 20), (25, 6), (32, 11), (27, 21), (27, 22), (18, 9), (37, 12), (24, 12),
       (32, 10), (6, 20), (53, 0), (31, 23), (27, 5), (26, 23), (39, 8), (51, 8), (35, 2),
       (50, 3), (36, 24), (45, 28), (40, 3), (3, 3), (40, 4), (23, 10), (34, 17), (41, 16),
       (9, 11), (28, 0), (28, 1), (0, 31), (52, 13), (5, 7), (51, 13), (28, 2), (29, 0), (22, 20),
       (38, 9), (2, 25), (33, 9), (47, 15), (48, 19), (46, 20), (10, 28), (29, 22), (8, 8),
       (42, 28), (49, 25), (12, 12), (47, 1), (16, 25), (44, 24), (14, 31), (13, 11), (18, 17),
       (18, 18), (1, 27), (15, 19), (17, 1), (43, 30), (11, 5), (30, 0), (39, 2), (20, 25),
       (21, 18), (4, 1), (19, 17)])
    (imports :=
      [(8, 0o411343340323341130244131220214133420141434110443414440131311410),
       (8, 0o344113230333411430114424310434113140323144330313144230221213120),
       (8, 0o144341110133424410313244330411333140324443130231221220214434320),
       (8, 0o413414240443421140313143430411343140324143130234211220221434320),
       (8, 0o143341410343124430413133440442133140123413410421212240244313220),
       (8, 0o114332410433424140413424340442133140123343410132242210244213320),
       (8, 0o144414310413443440311334130132443110334141330234432320133344310),
       (8, 0o431333440331432330211431320344231130443341440143344410142323410),
       (8, 0o434113440332141330423414340141312210241113420433441440341131330),
       (8, 0o143331110441234440341413430144131410434321440321344330314114230),
       (8, 0o333414330221344320441413240311441430434131140334441330134144310),
       (7, 0o431431040331140330134401310424041340430314240101444310),
       (8, 0o413434140343133130413423440441143140124313410324341230213214220),
       (8, 0o143331310424134440134433210443234340141314410341343430334321430),
       (8, 0o133344410243143320114433410413133140134414110334443330143314310),
       (8, 0o433124140341134330432113440411311340343212130414311440314133130),
       (8, 0o414411340113234110433444140143343310143123410341343430134433410),
       (8, 0o431411440311143330311341130344441130433111440311434330143443110),
       (6, 0o311440030113300110434001140430043340100434310),
       (8, 0o431114340314114330413341140443314140333113430444133340134433410),
       (8, 0o331314430141343310341441430131431410231131320344441330143441410),
       (8, 0o133144410314134330134133110434114340431414340334314330144311310),
       (8, 0o311134430413414140433411140413313340134343110334143330144134310),
       (8, 0o343444130344113430313143430314444130133413110344114330113443410),
       (8, 0o431133440143133310432131440311413330144312110233311420143344310),
       (8, 0o341434430133144410114331310443443140313314430314433130144343110),
       (8, 0o344133130343144430144344410343113430143314410433433440114413310),
       (8, 0o411413440311441130413441140332241130133143310333442330141423310),
       (8, 0o411314440134433110334431330144434310331144430134344310143341310),
       (8, 0o341443330431444440413131340134341110344443330313414430134334110),
       (8, 0o431334140143414310214331420313333130144344110434133440114334310),
       (8, 0o131143410443433340313131430314413130444443140313314430143344110),
       (8, 0o133144410334313330141443310143414410433431440314143330143443110),
       (8, 0o433311340441333340144313410134431410334134330441334340133144410),
       (8, 0o334441330143134310413444440131343110344413330341341430134434410),
       (8, 0o113433310431434140112423310414441140433342140413344340134243110),
       (8, 0o443333140141433410433443440411331340143343110443341440113433410),
       (8, 0o433334440413313340441433140143333410134331410444143340143334410),
       (8, 0o433114340114333310243313120113214410343133130444333440133123410),
       (8, 0o314434430343144130144434410141343410133314410344441330144333410),
       (8, 0o434413340111334310343144130343341430141133410433313440134431310),
       (8, 0o343144130114314410411323140313214130343431130344133430114223410),
       (8, 0o331311230434131340114421310444334140313114430341344130121233410),
       (8, 0o141434310144133410434141440124344310113314210424314140133433210),
       (8, 0o113433410333312130142423310441143440131332410433141340442211340),
       (8, 0o134432410241434320131244410134341310413341340312324130144433110),
       (8, 0o431443140143134310413441440133343110243413320413343440114433110),
       (8, 0o443314140314133430314143130134334110234114320124314310113434210),
       (8, 0o114334310413432140313414130441433140142343410324341430132142210),
       (8, 0o333414430414133340413343140141344110433113440434331340143433310),
       (8, 0o134314310443433340113444410413333140144143110344343430133434410),
       (8, 0o431443340343134330413441440431343140313413330443341140134433410),
       (8, 0o241331220211224420114321110433331140133324310411233340124233110),
       (8, 0o231414220134413310411331340143444110334141430434133340123344310),
       (8, 0o144231210432134440323114330241422220214313420311311130424144140),
       (8, 0o421134340243311220222411420342113230413332440414142140331113130),
       (8, 0o133244410134433310413343340144124110144443410134334410143414310),
       (8, 0o341244330113331410311331130234423120222431320144334210131342410),
       (8, 0o212222320331441130431442340143321310343241430312443430131433110),
       (8, 0o313431430114431110313323130424344140133343210431334340141233310),
       (8, 0o143114410143234410414133440113313110323124130344313230144333410),
       (8, 0o413134440411333140434333140413411340342334130414333440143342110),
       (8, 0o411324340131434110433341340314331330144243110434334440134434310),
       (8, 0o313411430211343120143433110411441440133133110321441330143343210),
       (8, 0o332134130114442310341332130314414430234341120144434310112344410),
       (8, 0o141134310143334410434311440413313340144334110444333440134134410),
       (8, 0o441143340312134430433431140433312340114413310443343140134334410)])
    (CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead66 <|
      CycleCode.dead_cons dead73 <|
      CycleCode.dead_cons dead74 <|
      CycleCode.dead_cons dead114 <|
      CycleCode.dead_cons dead139 <|
      CycleCode.dead_cons dead157 <|
      CycleCode.dead_cons dead169 <|
      CycleCode.dead_cons dead202 <|
      CycleCode.dead_cons dead242 <|
      CycleCode.dead_cons dead260 <|
      CycleCode.dead_cons dead263 <|
      CycleCode.dead_cons dead285 <|
      CycleCode.dead_cons dead344 <|
      CycleCode.dead_cons dead442 <|
      CycleCode.dead_cons dead474 <|
      CycleCode.dead_cons dead522 <|
      CycleCode.dead_cons dead542 <|
      CycleCode.dead_cons dead689 <|
      CycleCode.dead_cons dead715 <|
      CycleCode.dead_cons dead828 <|
      CycleCode.dead_cons dead1003 <|
      CycleCode.dead_cons dead1014 <|
      CycleCode.dead_cons dead1033 <|
      CycleCode.dead_cons dead1048 <|
      CycleCode.dead_cons dead1051 <|
      CycleCode.dead_cons dead1058 <|
      CycleCode.dead_cons dead1063 <|
      CycleCode.dead_cons dead1073 <|
      CycleCode.dead_cons dead1078 <|
      CycleCode.dead_cons dead1120 <|
      CycleCode.dead_cons dead1179 <|
      CycleCode.dead_cons dead1199 <|
      CycleCode.dead_cons dead1276 <|
      CycleCode.dead_cons dead1284 <|
      CycleCode.dead_cons dead1312 <|
      CycleCode.dead_cons dead1331 <|
      CycleCode.dead_cons dead1388 <|
      CycleCode.dead_cons dead1431 <|
      CycleCode.dead_cons dead1457 <|
      CycleCode.dead_cons dead1459 <|
      CycleCode.dead_cons dead1460 <|
      CycleCode.dead_cons dead1461 <|
      CycleCode.dead_cons dead1466 <|
      CycleCode.dead_cons dead1474 <|
      CycleCode.dead_cons dead1551 <|
      CycleCode.dead_cons dead1590 <|
      CycleCode.dead_cons dead1597 <|
      CycleCode.dead_cons dead1621 <|
      CycleCode.dead_cons dead1691 <|
      CycleCode.dead_cons dead1751 <|
      CycleCode.dead_cons dead1770 <|
      CycleCode.dead_cons dead1771 <|
      CycleCode.dead_cons dead1816 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
