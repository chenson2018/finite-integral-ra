/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part904
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part985
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1063
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1266
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1507
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1629
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1680
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1681
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1700
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2197
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2202
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2296
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2381
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2388
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2412
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2414
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2421
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2426
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2427
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2439
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2440
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2443
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2445
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2450
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2451
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2452
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2453
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2454
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2461
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2465
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2466
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2471
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2473
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2474
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2476
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2477
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2477. -/
def lemmas2477 : List CycleCode.ChunkLemma :=
  [⟨8, 0o321413430133144210413221340134443110441113340313424430344241130, 0, 1, 3, 4,
    [0x00413680547, 0x11618740652, 0x21027035168, 0x30161250784], [0, 1, 2, 3, 0]⟩,
   ⟨8, 0o312314430134433110413332340341434130344143430414331440243344120, 0, 1, 2, 4,
    [0x41006425318, 0x51115637482, 0x61050416238, 0x71306528341, 0x80323048615, 0x90143602785,
    0xa1431586427, 0xb0114203586, 0xc1230241856], [0, 1, 2, 3, 4, 5, 6, 7, 7, 8, 8]⟩,
   ⟨8, 0o143143210242111420143423410434112440332413330423144340221212220, 0, 1, 3, 3,
    [0xd1783157420, 0xe1678215304, 0xf1045270168, 0x101027164358], [0, 0, 1, 1, 2, 3]⟩,
   ⟨8, 0o433411440433131340411333340114443110313111130441334140141343410, 0, 1, 3, 2,
    [0x111205743826, 0x120507845263, 0x131608672354, 0x141370638245, 0x151100765480,
    0x161003276158, 0x171628630754, 0x180337268054, 0x190220657834, 0x1a1270236854,
    0x1b1785437260, 0x1c0050634178, 0x1d0360728354], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 5, 11,
    12]⟩,
   ⟨8, 0o113434410311144130413133140341441130433313440314411330244343120, 0, 1, 3, 2,
    [0x131608246537, 0x190260234857, 0x141340258673, 0x1a1240652837, 0x111203475862,
    0x171668250437, 0x1e1015230748, 0x120504873625, 0x180354628037, 0x1d0320468537,
    0x151100423780, 0x1b1783754620, 0x1f0783641502], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    12]⟩,
   ⟨8, 0o111413310443333140314331430134443110441134340143334410233341420, 0, 1, 2, 4,
    [0x110214653872, 0x130618267345, 0x191271246835, 0x170678231645, 0x200032140568,
    0x150100624581, 0x1b0784536721], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o123431410323444230343443230341443430433343440131441310144443310, 0, 1, 3, 4,
    [0x211040257138, 0x220442385701, 0x230574835201, 0x240453684210, 0x250137201485,
    0x261002371458, 0x270100010485, 0x281102147583, 0x290638567401, 0x2a0373258410,
    0x2b1020731658, 0x2c1160735182, 0x2d0021403758, 0x2e0121745083, 0x2f1628356410,
    0x300127145083, 0x311506834175, 0x320554837610, 0x270400085321, 0x330678652301], [0, 1, 2, 0,
    1, 3, 4, 5, 4, 6, 6, 7, 8, 9, 10, 11, 12, 6, 11, 13, 14, 6, 15, 8, 16, 6, 17, 18, 18, 18, 18,
    18, 19, 18, 18, 18]⟩]

/-- The networks of the lemmas of part 2477 are well formed and occur in no representation. -/
theorem dead2477 : ∀ p ∈ lemmas2477.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas904.map (fun l => (l.n, l.code)),
       lemmas985.map (fun l => (l.n, l.code)),
       lemmas1063.map (fun l => (l.n, l.code)),
       lemmas1266.map (fun l => (l.n, l.code)),
       lemmas1507.map (fun l => (l.n, l.code)),
       lemmas1629.map (fun l => (l.n, l.code)),
       lemmas1680.map (fun l => (l.n, l.code)),
       lemmas1681.map (fun l => (l.n, l.code)),
       lemmas1700.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2197.map (fun l => (l.n, l.code)),
       lemmas2202.map (fun l => (l.n, l.code)),
       lemmas2296.map (fun l => (l.n, l.code)),
       lemmas2381.map (fun l => (l.n, l.code)),
       lemmas2388.map (fun l => (l.n, l.code)),
       lemmas2412.map (fun l => (l.n, l.code)),
       lemmas2414.map (fun l => (l.n, l.code)),
       lemmas2421.map (fun l => (l.n, l.code)),
       lemmas2426.map (fun l => (l.n, l.code)),
       lemmas2427.map (fun l => (l.n, l.code)),
       lemmas2439.map (fun l => (l.n, l.code)),
       lemmas2440.map (fun l => (l.n, l.code)),
       lemmas2443.map (fun l => (l.n, l.code)),
       lemmas2445.map (fun l => (l.n, l.code)),
       lemmas2450.map (fun l => (l.n, l.code)),
       lemmas2451.map (fun l => (l.n, l.code)),
       lemmas2452.map (fun l => (l.n, l.code)),
       lemmas2453.map (fun l => (l.n, l.code)),
       lemmas2454.map (fun l => (l.n, l.code)),
       lemmas2461.map (fun l => (l.n, l.code)),
       lemmas2465.map (fun l => (l.n, l.code)),
       lemmas2466.map (fun l => (l.n, l.code)),
       lemmas2471.map (fun l => (l.n, l.code)),
       lemmas2473.map (fun l => (l.n, l.code)),
       lemmas2474.map (fun l => (l.n, l.code)),
       lemmas2476.map (fun l => (l.n, l.code))])
    (refs :=
      [(35, 0), (4, 9), (10, 28), (14, 26), (34, 8), (19, 24), (15, 5), (2, 31), (35, 1), (33, 7),
       (16, 25), (13, 23), (28, 5), (24, 30), (3, 12), (1, 11), (35, 3), (35, 4), (32, 12),
       (5, 7), (5, 8), (12, 0), (0, 13), (5, 10), (5, 11), (17, 7), (18, 9), (8, 14), (7, 11),
       (28, 20), (6, 30), (0, 14), (6, 31), (22, 3), (21, 10), (20, 26), (11, 8), (26, 25),
       (27, 16), (9, 5), (29, 8), (27, 10), (34, 11), (30, 11), (25, 9), (25, 17), (22, 1),
       (11, 9), (31, 5), (35, 2), (23, 10), (11, 11)])
    (imports :=
      [(8, 0o444324340321114430341334230311431430244211120424131440134344210),
       (8, 0o343432430314421430134213110343444330321344430112223210441141140),
       (8, 0o113441410332444130124343310134442210212444320331434130144442310),
       (8, 0o411431340323344130311331230222443120434331240411432340134344110),
       (8, 0o431432240431341340334111330443141340144334410312413430321114130),
       (8, 0o443313340111344410344433130441431440221134420133441210134341310),
       (8, 0o434141440324132330143434210433314440331413330411343340142331110),
       (8, 0o441233240134344410441341340143324410133331410433433340124433310),
       (8, 0o314144330432441140423234340131412210143443310314421430331343130),
       (8, 0o334421430443311340343114430142343410123233410111112210341133130),
       (8, 0o311344430434133140413411340112234110434413140324342330143124210),
       (8, 0o142434310443443440133242410432343340114343310314422130133434110),
       (8, 0o344321330132244410332434330113432310344222130411443440134344110),
       (8, 0o141241410431342440343321330314221430432433140411434340242222120),
       (8, 0o134312410141243310344244430342331430321124430232422220143431310),
       (8, 0o144133310432321440323144330241112220214333420143211110231414420),
       (8, 0o331444430414131340134341110322444330313414230324332130141443210),
       (8, 0o433443140431213340431133340131441310144421310313111430113344110),
       (8, 0o434341340333144330424114340413133240141414110131413410334111330),
       (8, 0o413344340113311110314343130134433110411434340114134110331441130),
       (8, 0o333414430144334310411433440341144130311131430114341110344311130),
       (6, 0o344130030344100430314004430130014110400314340),
       (8, 0o433114440434113340113133310314414130434113140424114340143344210),
       (8, 0o314311130134121110413344340431134140343113330441231440311413430),
       (8, 0o433431140143433310144113410114343410321344130341314230413131440),
       (8, 0o411143140134334110441331340311414430143431110443331440114343410),
       (8, 0o313344430341443130413113440431131140134443310134411310343114330),
       (8, 0o133134410314134330141433110344414430133311410134344310144343310),
       (8, 0o341433230134143410333411330114444310434313140123444310123144210),
       (8, 0o141134310443334440134331410431113340424334340114331210434314140),
       (8, 0o144231210414133440314314130434224140334314330431334340123124310),
       (8, 0o143243310133134410143413310144423410123413410333344230134143310),
       (8, 0o441113340134431410423341340434214240332143330433334340131422310),
       (8, 0o334414130433144340441314340233143420134111310434433340114114310),
       (8, 0o431334140413331340144331110143433410244334420414333440111344110),
       (8, 0o314234130133441110111344310443323140344341430314433430111434110),
       (8, 0o433334440313433330124443110114333210414344140134344110143434310),
       (8, 0o443331440341342430314133430143431110144334410331413430142344310),
       (8, 0o443133440341341430344313430142111410133334410443432340141113410),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o413334440134413110113343310443434140243343420434133440143443310),
       (8, 0o443433340113134410323443130124443210341313230413344440134441110),
       (8, 0o432131440444333340314132430134414110143334310141314410143343410),
       (8, 0o443134140341334430311243430443311140333331430444323340114433410),
       (8, 0o314431330343144130321444430343343230344311430311443430134434110),
       (8, 0o143433110113144410433333140344343330444313440213434420114334110),
       (8, 0o134332410114143310324344130341334230414314440332431130143434310),
       (8, 0o234331420141134310344444430443331440233314420131343310144433310),
       (8, 0o314332430132434110141434310344332430434341440332344330144334310),
       (8, 0o344313330142314410313444430443332140144133410133143410234434320),
       (8, 0o334234430433214340431434340433323340114321310444143140144334410),
       (8, 0o312344130134134110343442330344434430431413440334344330114441310)])
    (CycleCode.dead_cons dead904 <|
      CycleCode.dead_cons dead985 <|
      CycleCode.dead_cons dead1063 <|
      CycleCode.dead_cons dead1266 <|
      CycleCode.dead_cons dead1507 <|
      CycleCode.dead_cons dead1629 <|
      CycleCode.dead_cons dead1680 <|
      CycleCode.dead_cons dead1681 <|
      CycleCode.dead_cons dead1700 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2197 <|
      CycleCode.dead_cons dead2202 <|
      CycleCode.dead_cons dead2296 <|
      CycleCode.dead_cons dead2381 <|
      CycleCode.dead_cons dead2388 <|
      CycleCode.dead_cons dead2412 <|
      CycleCode.dead_cons dead2414 <|
      CycleCode.dead_cons dead2421 <|
      CycleCode.dead_cons dead2426 <|
      CycleCode.dead_cons dead2427 <|
      CycleCode.dead_cons dead2439 <|
      CycleCode.dead_cons dead2440 <|
      CycleCode.dead_cons dead2443 <|
      CycleCode.dead_cons dead2445 <|
      CycleCode.dead_cons dead2450 <|
      CycleCode.dead_cons dead2451 <|
      CycleCode.dead_cons dead2452 <|
      CycleCode.dead_cons dead2453 <|
      CycleCode.dead_cons dead2454 <|
      CycleCode.dead_cons dead2461 <|
      CycleCode.dead_cons dead2465 <|
      CycleCode.dead_cons dead2466 <|
      CycleCode.dead_cons dead2471 <|
      CycleCode.dead_cons dead2473 <|
      CycleCode.dead_cons dead2474 <|
      CycleCode.dead_cons dead2476 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
