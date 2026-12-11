/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part361
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part458
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part641
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part931
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part943
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part977
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1008
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1371
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1404
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1535
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1568
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1577
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1584
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1644
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1658
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1672
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1759
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1861
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1893
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1953
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1966
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1984
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2028
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2038
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2087
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2119
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2121
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2187
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2229
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2257
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2266
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2267
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2284
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2302
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2305
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2307
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2312
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2368
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2372
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2375
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2385
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2388
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2390
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2400
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2400. -/
def lemmas2400 : List CycleCode.ChunkLemma :=
  [⟨8, 0o413413340141233110232143420344441330143122410313314430133443110, 0, 1, 4, 3,
    [0x01200063810, 0x10356438710, 0x21648570136, 0x30517843056, 0x40200364810, 0x50063501248,
    0x61057310648], [0, 1, 2, 0, 0, 3, 4, 5, 1, 6, 0, 0, 3]⟩,
   ⟨8, 0o314143330244344120123414410213314220121433110343443230134131410, 0, 1, 3, 4,
    [0x10354628701, 0x21668571024, 0x61057201468, 0x01300048210, 0x30507862154, 0x40200246801,
    0x70781607324], [0, 1, 0, 2, 3, 3, 3, 4, 3, 3, 4, 5, 6]⟩,
   ⟨8, 0o231141420211431320344331130314411430344444130431334440141344310, 0, 1, 4, 3,
    [0x11364528301, 0x20658631024, 0x60063201458, 0x00300048210, 0x80272534801, 0x31503852164],
    [0, 0, 1, 2, 3, 3, 4, 5, 3, 3]⟩,
   ⟨8, 0o434343340411343340314244130431331140344434330413421440133434110, 0, 1, 2, 3,
    [0x90414280763, 0xa1020156738, 0xb1608627413, 0xc0024067138, 0xd0787342601, 0xe0608240135,
    0xf1781364502, 0x100253471820, 0x110006254178, 0x121163450287, 0x130105301286], [0, 1, 2, 3,
    1, 4, 5, 6, 7, 8, 9, 10]⟩,
   ⟨8, 0o144313410433341440343334330124233410143133210443434440141323410, 0, 1, 3, 2,
    [0x140001765238, 0x151257102836, 0x160275312860, 0x171031670258, 0x181507815623,
    0x191557813260, 0x1a1376508123, 0x1b0648235706], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨8, 0o444133240134312410124314310311214230432334140423131340122122210, 0, 1, 4, 4,
    [0x1c1576841320, 0x1d1261734820, 0x1e1410482673, 0x1f0437684120, 0x200570832416,
    0x211781437620], [0, 1, 0, 2, 3, 4, 5]⟩,
   ⟨8, 0o433341440144333310241333420133334410143431310221333420443333240, 0, 1, 4, 3,
    [0x220034607518, 0x230360278143, 0x01300078143], [0, 1, 2, 0]⟩,
   ⟨8, 0o441331440231343420143131310143131410134333410441413340143314410, 0, 1, 3, 3,
    [0x240205712836, 0x250326178503, 0x260253260871, 0x270045173068, 0x281276521830,
    0x01100004186, 0x290462785103, 0x2a0150146382, 0x2b1060154328, 0x2c0251763820, 0x2d0782153607,
    0x2e1552836107, 0x2f1628017563, 0x01300078132, 0x301515827063, 0x310417086523,
    0x320301578632], [0, 1, 2, 3, 4, 0, 5, 5, 5, 6, 7, 5, 5, 8, 9, 10, 11, 12, 5, 5, 13, 5, 5, 13,
    14, 15, 16]⟩]

/-- The networks of the lemmas of part 2400 are well formed and occur in no representation. -/
theorem dead2400 : ∀ p ∈ lemmas2400.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas361.map (fun l => (l.n, l.code)),
       lemmas458.map (fun l => (l.n, l.code)),
       lemmas641.map (fun l => (l.n, l.code)),
       lemmas931.map (fun l => (l.n, l.code)),
       lemmas943.map (fun l => (l.n, l.code)),
       lemmas977.map (fun l => (l.n, l.code)),
       lemmas1008.map (fun l => (l.n, l.code)),
       lemmas1371.map (fun l => (l.n, l.code)),
       lemmas1404.map (fun l => (l.n, l.code)),
       lemmas1535.map (fun l => (l.n, l.code)),
       lemmas1568.map (fun l => (l.n, l.code)),
       lemmas1576.map (fun l => (l.n, l.code)),
       lemmas1577.map (fun l => (l.n, l.code)),
       lemmas1584.map (fun l => (l.n, l.code)),
       lemmas1644.map (fun l => (l.n, l.code)),
       lemmas1658.map (fun l => (l.n, l.code)),
       lemmas1672.map (fun l => (l.n, l.code)),
       lemmas1759.map (fun l => (l.n, l.code)),
       lemmas1861.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1893.map (fun l => (l.n, l.code)),
       lemmas1953.map (fun l => (l.n, l.code)),
       lemmas1966.map (fun l => (l.n, l.code)),
       lemmas1984.map (fun l => (l.n, l.code)),
       lemmas2028.map (fun l => (l.n, l.code)),
       lemmas2038.map (fun l => (l.n, l.code)),
       lemmas2087.map (fun l => (l.n, l.code)),
       lemmas2119.map (fun l => (l.n, l.code)),
       lemmas2121.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2187.map (fun l => (l.n, l.code)),
       lemmas2229.map (fun l => (l.n, l.code)),
       lemmas2257.map (fun l => (l.n, l.code)),
       lemmas2266.map (fun l => (l.n, l.code)),
       lemmas2267.map (fun l => (l.n, l.code)),
       lemmas2284.map (fun l => (l.n, l.code)),
       lemmas2302.map (fun l => (l.n, l.code)),
       lemmas2305.map (fun l => (l.n, l.code)),
       lemmas2307.map (fun l => (l.n, l.code)),
       lemmas2312.map (fun l => (l.n, l.code)),
       lemmas2368.map (fun l => (l.n, l.code)),
       lemmas2372.map (fun l => (l.n, l.code)),
       lemmas2375.map (fun l => (l.n, l.code)),
       lemmas2385.map (fun l => (l.n, l.code)),
       lemmas2388.map (fun l => (l.n, l.code)),
       lemmas2390.map (fun l => (l.n, l.code))])
    (refs :=
      [(19, 5), (23, 16), (32, 31), (7, 9), (29, 0), (30, 14), (45, 19), (2, 23), (11, 19),
       (35, 24), (26, 16), (43, 30), (34, 2), (31, 5), (15, 7), (1, 2), (16, 29), (3, 14), (5, 4),
       (6, 12), (45, 24), (41, 20), (21, 10), (42, 16), (33, 22), (9, 24), (22, 28), (20, 22),
       (27, 31), (28, 7), (12, 0), (45, 28), (25, 2), (27, 21), (40, 13), (44, 0), (24, 11),
       (38, 15), (39, 0), (4, 15), (37, 0), (36, 16), (44, 27), (0, 14), (14, 27), (17, 17),
       (17, 21), (13, 12), (18, 25), (8, 15), (10, 7)])
    (imports :=
      [(5, 0o114400010434000140430004340100044310),
       (8, 0o123211410414433240313443130144324110134143410331344330143434310),
       (8, 0o124334310413413240131414110443333340144341410344143430133134410),
       (8, 0o334411330134314310134244310342444330331134430431122340134441310),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o113324410334134130412233340114434110343212130424324440144343210),
       (8, 0o141312210344341430341411430143434410433131440332443330421143340),
       (8, 0o413124440413233140434343140314313330144224110124334410143434210),
       (8, 0o431124140431434340431331340314411330344241130434334440114344310),
       (8, 0o143134410313414430114333110213413120334344130434133340144344310),
       (8, 0o133434110134432310234343320341144330311344430414331140312411130),
       (8, 0o241441320411243440431311140343441330344421430131433410333144330),
       (8, 0o313443130314142130331423130441144340331411430433441340412211340),
       (8, 0o143132310344433430431443440313114330314341130342343130133414410),
       (7, 0o132342010314340330314302130144034110420434440102434210),
       (8, 0o431212440331213330131341310134421310444121340332134430143444310),
       (8, 0o133214410434434340411333340314324130341141130424334440144331210),
       (8, 0o314313230341441130434444440323131330143144210333443430121413310),
       (8, 0o113444310313434130444433140331443430124444310334341230134344310),
       (7, 0o142424010443410440112302410434043140430242340104134310),
       (8, 0o141343310343442430141331410433133440341441330113433410232311120),
       (8, 0o344413330431441440132334310344141330114142410223434120431314240),
       (8, 0o433131440433143340414333340424113140134314210131434310143314310),
       (8, 0o344413330341342430114334410313441130344134130413433440132344110),
       (8, 0o341413430443114440211321420433343140343111330443133440144233410),
       (8, 0o314343430444113140233144420333134330144413310433113440143414310),
       (8, 0o133141410313344330414433140413413140233434120331443330144343310),
       (8, 0o121342310441334240131431410433331340434431340412343340134334110),
       (8, 0o333414230241342320231133420141241310431131440324411330222321220),
       (8, 0o133414210441331340133423410413241340212133120134343110221222320),
       (8, 0o113314410232222120314343330111332110443124140334231430142433310),
       (8, 0o144334210414332440131324110142434310112331410414332140222242120),
       (8, 0o211343420422212140421421240433432240143421310133143410142243310),
       (8, 0o333112330144131310434123440133214310342114330422313440231222220),
       (8, 0o143344310433231440341313330434433440311421330344334130331141430),
       (8, 0o334434430244433320412314440113344110313342130344333130143133410),
       (8, 0o341434330413242440134341110433443340113324310414433140132443110),
       (8, 0o343134130441231440131133410144311310134321410344314330411334440),
       (8, 0o432314140114433310341342130314434430341141130334334430113441310),
       (8, 0o131113210144321310131431410344414330414131440333244130121344310),
       (8, 0o334114330243114320412344440311313130441112140344131430334431430),
       (8, 0o344243130313441430141434110133423410134441310133443310411344340),
       (8, 0o311241330113434110343341130314423430143443110411334440134443110),
       (8, 0o432414340141334310144342410134241410133134310134334310134423310),
       (8, 0o142413310143341410431342440143343310114131410333433130431434340),
       (8, 0o332143130431343340134112310423411340143434210343413430413143440),
       (8, 0o433214340414334340134413110143424310343134430114343410334143130),
       (8, 0o433444140443213340134433410113443310334424130234143320113344310),
       (8, 0o143113410143423410314133430434113140334144330433214340143314310),
       (8, 0o113414310434433140333443330114444310231143120344344330133441410),
       (8, 0o134334410113434310412434140443333140144342410134343410144334310)])
    (CycleCode.dead_cons dead361 <|
      CycleCode.dead_cons dead458 <|
      CycleCode.dead_cons dead641 <|
      CycleCode.dead_cons dead931 <|
      CycleCode.dead_cons dead943 <|
      CycleCode.dead_cons dead977 <|
      CycleCode.dead_cons dead1008 <|
      CycleCode.dead_cons dead1371 <|
      CycleCode.dead_cons dead1404 <|
      CycleCode.dead_cons dead1535 <|
      CycleCode.dead_cons dead1568 <|
      CycleCode.dead_cons dead1576 <|
      CycleCode.dead_cons dead1577 <|
      CycleCode.dead_cons dead1584 <|
      CycleCode.dead_cons dead1644 <|
      CycleCode.dead_cons dead1658 <|
      CycleCode.dead_cons dead1672 <|
      CycleCode.dead_cons dead1759 <|
      CycleCode.dead_cons dead1861 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1893 <|
      CycleCode.dead_cons dead1953 <|
      CycleCode.dead_cons dead1966 <|
      CycleCode.dead_cons dead1984 <|
      CycleCode.dead_cons dead2028 <|
      CycleCode.dead_cons dead2038 <|
      CycleCode.dead_cons dead2087 <|
      CycleCode.dead_cons dead2119 <|
      CycleCode.dead_cons dead2121 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2187 <|
      CycleCode.dead_cons dead2229 <|
      CycleCode.dead_cons dead2257 <|
      CycleCode.dead_cons dead2266 <|
      CycleCode.dead_cons dead2267 <|
      CycleCode.dead_cons dead2284 <|
      CycleCode.dead_cons dead2302 <|
      CycleCode.dead_cons dead2305 <|
      CycleCode.dead_cons dead2307 <|
      CycleCode.dead_cons dead2312 <|
      CycleCode.dead_cons dead2368 <|
      CycleCode.dead_cons dead2372 <|
      CycleCode.dead_cons dead2375 <|
      CycleCode.dead_cons dead2385 <|
      CycleCode.dead_cons dead2388 <|
      CycleCode.dead_cons dead2390 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
