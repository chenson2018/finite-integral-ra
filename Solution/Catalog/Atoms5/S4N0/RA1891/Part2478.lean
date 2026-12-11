/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part808
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part834
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part850
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part916
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part961
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1213
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1237
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2068
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2181
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2205
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2217
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2257
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2274
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2365
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2391
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2414
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2421
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2423
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2431
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2436
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2440
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2450
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2453
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2460
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2463
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2464
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2465
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2466
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2471
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2472
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2473
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2474
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2475
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2477
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2478
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2478. -/
def lemmas2478 : List CycleCode.ChunkLemma :=
  [⟨8, 0o312144430423443140143142210314113430131443110334414330143411310, 0, 1, 2, 4,
    [0x01432785601, 0x10502815367, 0x20307328651, 0x31303268751, 0x40336078251, 0x50227306851,
    0x60030724568, 0x71237625810, 0x81221756830, 0x91120374586, 0xa1678206315, 0xb1628765103], [0,
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11]⟩,
   ⟨8, 0o431414240343424330441331440334143430134141310134234310124314310, 0, 1, 4, 4,
    [0xc0442386501, 0xd0536845201, 0xe0334678501, 0xf0117042385, 0x100784537610, 0x111457486301,
    0x120113265084, 0x130534862501, 0x141437584601, 0x150103147285, 0x161648675210,
    0x170567824501, 0x180140312586, 0x190156410283], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 10, 11, 12,
    12, 13]⟩,
   ⟨8, 0o341143330333414430443141340231113420323443330113111210234413120, 0, 1, 2, 1,
    [0x1a1007423568, 0x1b1021370568, 0x1c0107523486], [0, 1, 2]⟩,
   ⟨8, 0o314243230443343140131144410433123340434431340413413340123414110, 0, 1, 3, 3,
    [0x1d1400086310, 0x1e0067104238, 0x1f0061720438, 0x1d0100040583, 0x200467382410,
    0x210532864751, 0x221047135628, 0x231678236015, 0x240668437210, 0x251367328410,
    0x261041563728, 0x271157610283, 0x280121547086, 0x290227364851, 0x2a1365128473,
    0x2b0020147568, 0x2c1678346251, 0x2d0557843610, 0x2e0001456238, 0x1d0100020583], [0, 0, 1, 0,
    0, 0, 0, 2, 0, 0, 0, 0, 3, 3, 4, 5, 6, 4, 7, 8, 9, 10, 8, 7, 0, 11, 0, 0, 11, 0, 0, 3, 12, 13,
    14, 15, 16, 17, 0, 0, 18, 19, 19, 0, 0, 0, 19, 19]⟩]

/-- The networks of the lemmas of part 2478 are well formed and occur in no representation. -/
theorem dead2478 : ∀ p ∈ lemmas2478.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas808.map (fun l => (l.n, l.code)),
       lemmas834.map (fun l => (l.n, l.code)),
       lemmas850.map (fun l => (l.n, l.code)),
       lemmas916.map (fun l => (l.n, l.code)),
       lemmas961.map (fun l => (l.n, l.code)),
       lemmas1213.map (fun l => (l.n, l.code)),
       lemmas1237.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2068.map (fun l => (l.n, l.code)),
       lemmas2181.map (fun l => (l.n, l.code)),
       lemmas2205.map (fun l => (l.n, l.code)),
       lemmas2217.map (fun l => (l.n, l.code)),
       lemmas2257.map (fun l => (l.n, l.code)),
       lemmas2274.map (fun l => (l.n, l.code)),
       lemmas2365.map (fun l => (l.n, l.code)),
       lemmas2391.map (fun l => (l.n, l.code)),
       lemmas2414.map (fun l => (l.n, l.code)),
       lemmas2421.map (fun l => (l.n, l.code)),
       lemmas2423.map (fun l => (l.n, l.code)),
       lemmas2431.map (fun l => (l.n, l.code)),
       lemmas2436.map (fun l => (l.n, l.code)),
       lemmas2440.map (fun l => (l.n, l.code)),
       lemmas2450.map (fun l => (l.n, l.code)),
       lemmas2453.map (fun l => (l.n, l.code)),
       lemmas2460.map (fun l => (l.n, l.code)),
       lemmas2463.map (fun l => (l.n, l.code)),
       lemmas2464.map (fun l => (l.n, l.code)),
       lemmas2465.map (fun l => (l.n, l.code)),
       lemmas2466.map (fun l => (l.n, l.code)),
       lemmas2471.map (fun l => (l.n, l.code)),
       lemmas2472.map (fun l => (l.n, l.code)),
       lemmas2473.map (fun l => (l.n, l.code)),
       lemmas2474.map (fun l => (l.n, l.code)),
       lemmas2475.map (fun l => (l.n, l.code)),
       lemmas2477.map (fun l => (l.n, l.code))])
    (refs :=
      [(14, 25), (34, 0), (10, 25), (6, 17), (21, 2), (21, 3), (1, 24), (26, 15), (17, 27),
       (2, 23), (11, 17), (17, 28), (29, 2), (5, 0), (22, 25), (0, 25), (32, 2), (30, 13),
       (34, 1), (31, 0), (20, 21), (25, 7), (18, 24), (10, 10), (8, 0), (12, 1), (4, 1), (34, 2),
       (4, 2), (7, 5), (31, 11), (16, 3), (19, 14), (23, 15), (28, 15), (13, 11), (26, 19),
       (17, 31), (27, 19), (3, 26), (3, 25), (33, 9), (24, 4), (3, 27), (34, 6), (9, 19),
       (15, 13)])
    (imports :=
      [(8, 0o114341410314344130214334120112334110331434130431432340144331310),
       (8, 0o321413430133144210413221340134443110441113340313424430344241130),
       (8, 0o413234140141314110133433410143321310144333410444143440114334410),
       (8, 0o144233110144134410313444430143324110233313420133343310114433310),
       (8, 0o311314330332444130423411340141432210144143410334441430134144310),
       (8, 0o413413340143214110133433410324143330244123220443144440134314410),
       (8, 0o111343410431432140421321340134131210123441310413334240142213110),
       (8, 0o141334110431233440334341330414431340113324110324334130113443210),
       (8, 0o434311440313341330141134110323333430144131210321413430141334210),
       (8, 0o413141340131324110143343310212411420142433110231232420134442310),
       (8, 0o133413110421433340431443240411341340433141140433341340113433310),
       (8, 0o433444140112323310413313140334442130133433310144234310113143410),
       (8, 0o331441430134131310134431310114444310342414130331344430141342310),
       (8, 0o313414330143442110133443410431443340133143310314441330132443110),
       (8, 0o334144330412414340413424140132412110144443310334142430134244310),
       (8, 0o414134340211423120134434110332411330131344310144242310133341410),
       (8, 0o241114420431441440433331340433411340442143340244433420141342410),
       (8, 0o431434440113323310234131120143343310432334440344213330143332410),
       (8, 0o312314430134433110413332340341434130344143430414331440243344120),
       (8, 0o313144330143414110141443410434213440131441310334144330134421310),
       (8, 0o331443430421323340134441210123341310313434230323243130143433210),
       (8, 0o411234340334114130441431340131424410123311310414141240334343130),
       (8, 0o431343140111333310343231130413231440144433110143323410113324410),
       (8, 0o414434240211324120431444140313141330414331140334243130124414310),
       (8, 0o134343410413344340314134130134233110144434310333414430144324310),
       (8, 0o343314430424413440413333240114334110344143130414134440143334110),
       (8, 0o411433240131342110423421340443241240341333430423443440222221220),
       (8, 0o143143210242111420143423410434112440332413330423144340221212220),
       (8, 0o341312430441123440344231430332431430223114320232222220243343320),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o343433430324421430134333210114344310341344130413234440141331110),
       (8, 0o433343440341333330424213440134131210143434310423324440143113210),
       (8, 0o331344330214432320444341140113334410341444130314333430132431110),
       (8, 0o443423340133414410112333310434443140413242340133134110134343310),
       (8, 0o343134130421431440413343240443311140314343430434333140111434310),
       (8, 0o232424120131443310341312330434441440433241340134434310113143310),
       (8, 0o143334310241133420443313440243431420432313440414333340133142110),
       (8, 0o444133440232342420333434330143112310244333420413443440142314110),
       (8, 0o413334240134434110341143330444334440233341420314314330124433110),
       (8, 0o131314410442312340344341430134432410143134310434134440142443310),
       (8, 0o413413340133134110114343310411443140213114120333331130134443310),
       (8, 0o443331440234113420344333330444434440113314410331134130143343310),
       (8, 0o334134430113114310344444130443313440113314410334143130244433320),
       (8, 0o143413310112433410331433130414242340131141110433344340133321310),
       (8, 0o123431410323444230343443230341443430433343440131441310144443310),
       (8, 0o141341410142332410241331420443132440334431430431333340142314310),
       (8, 0o114314310314433130143414110413334440334143130444343340133134410)])
    (CycleCode.dead_cons dead808 <|
      CycleCode.dead_cons dead834 <|
      CycleCode.dead_cons dead850 <|
      CycleCode.dead_cons dead916 <|
      CycleCode.dead_cons dead961 <|
      CycleCode.dead_cons dead1213 <|
      CycleCode.dead_cons dead1237 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2068 <|
      CycleCode.dead_cons dead2181 <|
      CycleCode.dead_cons dead2205 <|
      CycleCode.dead_cons dead2217 <|
      CycleCode.dead_cons dead2257 <|
      CycleCode.dead_cons dead2274 <|
      CycleCode.dead_cons dead2365 <|
      CycleCode.dead_cons dead2391 <|
      CycleCode.dead_cons dead2414 <|
      CycleCode.dead_cons dead2421 <|
      CycleCode.dead_cons dead2423 <|
      CycleCode.dead_cons dead2431 <|
      CycleCode.dead_cons dead2436 <|
      CycleCode.dead_cons dead2440 <|
      CycleCode.dead_cons dead2450 <|
      CycleCode.dead_cons dead2453 <|
      CycleCode.dead_cons dead2460 <|
      CycleCode.dead_cons dead2463 <|
      CycleCode.dead_cons dead2464 <|
      CycleCode.dead_cons dead2465 <|
      CycleCode.dead_cons dead2466 <|
      CycleCode.dead_cons dead2471 <|
      CycleCode.dead_cons dead2472 <|
      CycleCode.dead_cons dead2473 <|
      CycleCode.dead_cons dead2474 <|
      CycleCode.dead_cons dead2475 <|
      CycleCode.dead_cons dead2477 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
