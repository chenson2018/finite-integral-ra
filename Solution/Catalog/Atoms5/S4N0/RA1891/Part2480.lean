/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1419
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1463
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1573
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1599
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1612
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1629
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1644
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1681
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2184
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2421
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2426
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2437
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2451
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2454
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2459
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2460
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2461
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2466
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2467
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2469
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2470
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2471
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2472
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2473
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2474
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2475
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2479
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2480
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2480. -/
def lemmas2480 : List CycleCode.ChunkLemma :=
  [⟨8, 0o343231130443131440344133430314123430144314110131314410311314330, 0, 1, 4, 1,
    [0x00537810564, 0x11200015860, 0x21526830451, 0x31431580264, 0x41502813546, 0x50553802146,
    0x61413082546, 0x70114520683, 0x10400083140, 0x80785302164, 0x90608153264, 0xa1402385146,
    0xb1780135246, 0xc0352108346, 0xd1781053264, 0xe1064150738, 0xf1658132046, 0x100156347081,
    0x110225143806, 0x121628105346, 0x131051476038, 0x141335108264, 0x151235201846,
    0x160303218546, 0x171116530784, 0x180520813564], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 16, 1, 17, 18, 19, 20, 8, 8, 8, 21, 22, 23, 24, 25]⟩,
   ⟨8, 0o131443310331244330413441340431341140113423310443441140234433420, 0, 1, 4, 2,
    [0x191074123508, 0xe0052473108, 0x11400082574, 0x1a1456482730, 0x1b1075031428, 0x1c0147103582,
    0x1d0043617508, 0x1e0176135084, 0x1f1050314728, 0x201525807413, 0x210135217480,
    0x221121073485], [0, 0, 1, 1, 2, 3, 2, 4, 5, 6, 7, 8, 8, 2, 9, 2, 10, 11]⟩,
   ⟨8, 0o312434430134433110313142330414444140333343130144314310243443420, 0, 1, 3, 2,
    [0x230245720863, 0x241350328647, 0x190042165308, 0x1f0030512468, 0xe1036245108,
    0x250787036512, 0x260003472568, 0x1b0043051268, 0x271470683421, 0x281127305486,
    0x1c1124105386, 0x200563804215, 0x220161045283, 0x291075320468, 0x2a1523806574,
    0x211153614280, 0x10400086342], [0, 1, 2, 2, 3, 3, 4, 4, 5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12,
    13, 14, 15, 16, 16, 16, 16]⟩]

/-- The networks of the lemmas of part 2480 are well formed and occur in no representation. -/
theorem dead2480 : ∀ p ∈ lemmas2480.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1419.map (fun l => (l.n, l.code)),
       lemmas1463.map (fun l => (l.n, l.code)),
       lemmas1573.map (fun l => (l.n, l.code)),
       lemmas1599.map (fun l => (l.n, l.code)),
       lemmas1612.map (fun l => (l.n, l.code)),
       lemmas1629.map (fun l => (l.n, l.code)),
       lemmas1644.map (fun l => (l.n, l.code)),
       lemmas1681.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2184.map (fun l => (l.n, l.code)),
       lemmas2421.map (fun l => (l.n, l.code)),
       lemmas2426.map (fun l => (l.n, l.code)),
       lemmas2437.map (fun l => (l.n, l.code)),
       lemmas2451.map (fun l => (l.n, l.code)),
       lemmas2454.map (fun l => (l.n, l.code)),
       lemmas2459.map (fun l => (l.n, l.code)),
       lemmas2460.map (fun l => (l.n, l.code)),
       lemmas2461.map (fun l => (l.n, l.code)),
       lemmas2466.map (fun l => (l.n, l.code)),
       lemmas2467.map (fun l => (l.n, l.code)),
       lemmas2469.map (fun l => (l.n, l.code)),
       lemmas2470.map (fun l => (l.n, l.code)),
       lemmas2471.map (fun l => (l.n, l.code)),
       lemmas2472.map (fun l => (l.n, l.code)),
       lemmas2473.map (fun l => (l.n, l.code)),
       lemmas2474.map (fun l => (l.n, l.code)),
       lemmas2475.map (fun l => (l.n, l.code)),
       lemmas2479.map (fun l => (l.n, l.code))])
    (refs :=
      [(20, 16), (8, 5), (1, 25), (5, 12), (20, 1), (20, 6), (20, 7), (0, 12), (4, 1), (6, 2),
       (3, 20), (20, 8), (20, 9), (20, 5), (27, 1), (5, 7), (9, 18), (10, 7), (5, 10), (7, 12),
       (5, 8), (11, 9), (5, 11), (14, 1), (2, 19), (27, 0), (19, 8), (26, 2), (23, 5), (23, 22),
       (24, 3), (16, 17), (22, 15), (21, 1), (16, 18), (20, 0), (25, 4), (11, 24), (18, 6),
       (17, 6), (13, 6), (12, 12), (15, 19)])
    (imports :=
      [(8, 0o214443320411433140143114110313441430311443130433313140433141340),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o141413110341334430131411410343341330144131410433343440114134310),
       (8, 0o331314430114143310343341130341134430411113440114431110343411130),
       (8, 0o434341140411311340113124110313431130344433130431113440311244330),
       (8, 0o443413440141433410431133440331141330111141310433311140443311340),
       (8, 0o341113430311344430344111130434111440311134330433414140344111330),
       (8, 0o411331440311433130434441140313131330144344110331343430143414310),
       (8, 0o424311140434143240414334340331134130111114310341431130413311440),
       (8, 0o433431140142321310141343410444342440133331410111234310411433140),
       (8, 0o433441140143111310233443420311443330143413110341141430311443430),
       (8, 0o312344130434411140311342330314434130343441130114134410311443130),
       (8, 0o413443440133111110314433330441143140233414420333141330441313340),
       (8, 0o133441110413143340434113140333443330144414310111413410313144130),
       (8, 0o343144230341441430141313410433311440133441310224433320421133240),
       (8, 0o413344340113311110314343130134433110411434340114134110331441130),
       (8, 0o443433140343143430324143430311443230131314110433411340113441310),
       (8, 0o411143140134334110441331340311414430143431110443331440114343410),
       (8, 0o314311130134121110413344340431134140343113330441231440311413430),
       (8, 0o143343410314431430431423140412434340143441110333342430141243310),
       (8, 0o333414430144334310411433440341144130311131430114341110344311130),
       (8, 0o313344430341443130413113440431131140134443310134411310343114330),
       (8, 0o433431140143433310144113410114343410321344130341314230413131440),
       (8, 0o413411340341433130343443430324441430131143210441344340233441420),
       (8, 0o341141130434311440133141310413414340433433140431113340411443340),
       (8, 0o143344410143341410313223430143133110144433410314423430341214130),
       (8, 0o431441340422113340441341240114342410313411130341134130433433440),
       (8, 0o443413440313341430424333140131443210132134310433431340141342310),
       (8, 0o113444310334334130214243320344444130131434410234324320134441310),
       (8, 0o431143140114134310413411140342214130333413430413342340414123140),
       (8, 0o134333110413423340142214110134433410414342340433224140113144310),
       (8, 0o313344230424433140133133210143234310141443410344313430123321410),
       (8, 0o413343140134331110314233330442434140143434410133322410111343310),
       (8, 0o111443310343414130443241440312243430113443110333122130434423340),
       (8, 0o333142430241123320444333440311411430331414130432231340143341310),
       (8, 0o321443430134311210341341330414344440333431130113134310441433140),
       (8, 0o314414130434433140413334340131444110133143310444331340213343420),
       (8, 0o131142310443143340334241430413313340134414110132423310133434310),
       (8, 0o344443330443141440213314420313443130343413130143433410131143410),
       (8, 0o341324330444332440134341410214234320344234130134334410132424310),
       (8, 0o443414340331234430413233340334441130431123340144324310134341410),
       (8, 0o134324110143413310443314440313333430344243130414133440113134110),
       (8, 0o433344140143133310413313440433333140144413310144333410213134420)])
    (CycleCode.dead_cons dead1419 <|
      CycleCode.dead_cons dead1463 <|
      CycleCode.dead_cons dead1573 <|
      CycleCode.dead_cons dead1599 <|
      CycleCode.dead_cons dead1612 <|
      CycleCode.dead_cons dead1629 <|
      CycleCode.dead_cons dead1644 <|
      CycleCode.dead_cons dead1681 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2184 <|
      CycleCode.dead_cons dead2421 <|
      CycleCode.dead_cons dead2426 <|
      CycleCode.dead_cons dead2437 <|
      CycleCode.dead_cons dead2451 <|
      CycleCode.dead_cons dead2454 <|
      CycleCode.dead_cons dead2459 <|
      CycleCode.dead_cons dead2460 <|
      CycleCode.dead_cons dead2461 <|
      CycleCode.dead_cons dead2466 <|
      CycleCode.dead_cons dead2467 <|
      CycleCode.dead_cons dead2469 <|
      CycleCode.dead_cons dead2470 <|
      CycleCode.dead_cons dead2471 <|
      CycleCode.dead_cons dead2472 <|
      CycleCode.dead_cons dead2473 <|
      CycleCode.dead_cons dead2474 <|
      CycleCode.dead_cons dead2475 <|
      CycleCode.dead_cons dead2479 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
