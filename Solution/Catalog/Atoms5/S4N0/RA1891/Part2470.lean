/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part740
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part800
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part902
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part937
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1303
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1310
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1514
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1542
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2142
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2185
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2202
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2244
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2257
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2315
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2324
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2348
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2389
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2408
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2420
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2446
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2449
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2451
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2460
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2467
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2468
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2470
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2470. -/
def lemmas2470 : List CycleCode.ChunkLemma :=
  [⟨8, 0o441231140312331430314431130143422110231334420131343310411341340, 0, 1, 1, 4,
    [0x00171462085, 0x11648520317, 0x21046751028, 0x30010274658, 0x41001746258, 0x50678520164,
    0x61245036821, 0x71373518642], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨8, 0o111443310343414130443241440312243430113443110333122130434423340, 0, 1, 4, 3,
    [0x81226574801, 0x91060742358], [0, 1]⟩,
   ⟨8, 0o143341110213434420331343130411133340344441130431331440314414330, 0, 1, 2, 2,
    [0xa0014327058, 0xb0112376084, 0xc1051407638, 0xd0025710438, 0xe1123671084, 0xf0110576483,
    0x100140567183, 0x110301208537, 0x120004316758, 0x130000260148, 0x140054172038,
    0x150101762384, 0x161021347058, 0x171417380542, 0x180121570483, 0x191124715083,
    0x1a0017504238, 0x1b1014750238, 0x1c1113276084, 0x1d0163201784, 0x1e1062310748,
    0x1f1121347085, 0x110300518237, 0x200363528017], [0, 1, 0, 2, 3, 4, 5, 3, 6, 7, 8, 9, 9, 9, 9,
    9, 9, 10, 11, 10, 12, 11, 12, 13, 14, 15, 13, 14, 2, 16, 17, 5, 16, 18, 19, 20, 9, 9, 9, 9,
    21, 22, 21, 6, 23, 8, 22]⟩,
   ⟨8, 0o114133210344113130343144430343414430143313410413113440123443110, 0, 1, 3, 3,
    [0x210057613048, 0x221253476801, 0x231113605784, 0x240787453610, 0x250234276815,
    0x261787453601, 0x271400083410, 0x280784653701, 0x291787435610, 0x2a1165341780,
    0x2b1015607348, 0x2c0564835720, 0x2d0100120384], [0, 1, 2, 3, 4, 5, 6, 6, 6, 6, 6, 7, 8, 9,
    10, 0, 11, 3, 12]⟩]

/-- The networks of the lemmas of part 2470 are well formed and occur in no representation. -/
theorem dead2470 : ∀ p ∈ lemmas2470.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas740.map (fun l => (l.n, l.code)),
       lemmas800.map (fun l => (l.n, l.code)),
       lemmas902.map (fun l => (l.n, l.code)),
       lemmas937.map (fun l => (l.n, l.code)),
       lemmas1303.map (fun l => (l.n, l.code)),
       lemmas1310.map (fun l => (l.n, l.code)),
       lemmas1514.map (fun l => (l.n, l.code)),
       lemmas1542.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2142.map (fun l => (l.n, l.code)),
       lemmas2185.map (fun l => (l.n, l.code)),
       lemmas2202.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2244.map (fun l => (l.n, l.code)),
       lemmas2257.map (fun l => (l.n, l.code)),
       lemmas2315.map (fun l => (l.n, l.code)),
       lemmas2324.map (fun l => (l.n, l.code)),
       lemmas2348.map (fun l => (l.n, l.code)),
       lemmas2389.map (fun l => (l.n, l.code)),
       lemmas2408.map (fun l => (l.n, l.code)),
       lemmas2420.map (fun l => (l.n, l.code)),
       lemmas2446.map (fun l => (l.n, l.code)),
       lemmas2449.map (fun l => (l.n, l.code)),
       lemmas2451.map (fun l => (l.n, l.code)),
       lemmas2460.map (fun l => (l.n, l.code)),
       lemmas2467.map (fun l => (l.n, l.code)),
       lemmas2468.map (fun l => (l.n, l.code))])
    (refs :=
      [(15, 17), (3, 25), (14, 18), (26, 4), (5, 23), (13, 22), (17, 8), (9, 19), (26, 5),
       (24, 17), (0, 29), (6, 10), (2, 11), (1, 7), (6, 11), (2, 12), (2, 13), (26, 0), (2, 14),
       (4, 15), (1, 2), (6, 12), (1, 3), (1, 9), (1, 5), (1, 4), (1, 8), (1, 6), (6, 13), (6, 14),
       (6, 15), (1, 0), (7, 6), (18, 17), (19, 8), (10, 13), (23, 16), (11, 12), (25, 5), (8, 5),
       (21, 8), (20, 27), (16, 6), (22, 2), (26, 6), (12, 22)])
    (imports :=
      [(8, 0o114313410331444130144134310313331430314144130133413110144334310),
       (8, 0o443314140111434410341333130421431440131141210424331340114341210),
       (8, 0o114433310344144130311444430343144130313311430413443140134413110),
       (8, 0o411334440314131130343411130144234410131313410344344330141121410),
       (7, 0o144133010134320410134404310443014340310334430103243110),
       (8, 0o243114120111444410434333140313411330414144140334433130114344310),
       (8, 0o431113440414133340111431110242414120444111440233342420143344310),
       (8, 0o231431420144212310314431430344144130432324440141144310342312430),
       (8, 0o343114430413131440131323110134413310222111320344334230341242430),
       (8, 0o313344230424433140133133210143234310141443410344313430123321410),
       (8, 0o144133210413132440334314130431113340142314310423331440222112220),
       (8, 0o441332140344311430334141430111334310421334140212111220211431120),
       (8, 0o443324240141432410141343410133231410142241310414333440122422110),
       (8, 0o144313110434332440113344310314234130142133110433334440112422310),
       (8, 0o433341140443313340143213410111433410421433140211121220413141140),
       (8, 0o331312430414124340423231140132334210123113310342222230144333410),
       (8, 0o131312410441324340243231420131331410123133310242221220244333420),
       (7, 0o432341040311340330244102120221031420340434230301411430),
       (8, 0o143414210411332440433323140313241330122133110424333240222222220),
       (6, 0o434120040431200340312004330120011110100222210),
       (8, 0o334143130131142310143424310413211440332413130423443340112222210),
       (8, 0o314342130134421110143134310432134440321443330142212210211311420),
       (8, 0o341341230311442430343411130414231440132443110321444330222122220),
       (8, 0o132441310421343340134342210214241320314434130411434140133424110),
       (8, 0o414312340313124130443134140134333410124113310342214230134334410),
       (8, 0o133142410414143340131143110442314340314411430232412120143434310),
       (8, 0o133144210413434340431323140134213310143441310324334430124223210),
       (8, 0o114433210441134140313414430314241130432313140423344340124122210),
       (8, 0o331442130444313340334211430113444310311434130212123120313141130),
       (8, 0o344312130344314430344214430312134430121134110132122210414111340),
       (8, 0o344311230434312440334314330411234340112134110431131140322122330),
       (8, 0o341342130311424430343241130412431440123443110232222220114443310),
       (8, 0o324243130332443230124344310234422220221444320313434230113441110),
       (8, 0o131443110131242310143421310413341440334423130433443340112234310),
       (8, 0o341443130413343440331341130112443310241431120443432440113441410),
       (8, 0o311144430343134130441231440324313430144411210234324420144334310),
       (8, 0o241423320411132440334341130431441340443214340133331410132443310),
       (8, 0o311444430444433140311431430113144110213441120334343130143313310),
       (8, 0o234324420311124330443344140343131430343213430414233440144413110),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o411123340433443140341311330414113440134241110233434320133114310),
       (8, 0o231124420311142330443431140333411430413213340144443110142343410),
       (8, 0o433111440341133330431143440433311340441111340221313420443431240),
       (8, 0o111434410431341140413311340243441120132333410434433340141142310),
       (8, 0o414311340433444140412334340411333140134142110321431330134334210),
       (6, 0o414330040114400110334004130430034340100344310)])
    (CycleCode.dead_cons dead740 <|
      CycleCode.dead_cons dead800 <|
      CycleCode.dead_cons dead902 <|
      CycleCode.dead_cons dead937 <|
      CycleCode.dead_cons dead1303 <|
      CycleCode.dead_cons dead1310 <|
      CycleCode.dead_cons dead1514 <|
      CycleCode.dead_cons dead1542 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2142 <|
      CycleCode.dead_cons dead2185 <|
      CycleCode.dead_cons dead2202 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2244 <|
      CycleCode.dead_cons dead2257 <|
      CycleCode.dead_cons dead2315 <|
      CycleCode.dead_cons dead2324 <|
      CycleCode.dead_cons dead2348 <|
      CycleCode.dead_cons dead2389 <|
      CycleCode.dead_cons dead2408 <|
      CycleCode.dead_cons dead2420 <|
      CycleCode.dead_cons dead2446 <|
      CycleCode.dead_cons dead2449 <|
      CycleCode.dead_cons dead2451 <|
      CycleCode.dead_cons dead2460 <|
      CycleCode.dead_cons dead2467 <|
      CycleCode.dead_cons dead2468 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
