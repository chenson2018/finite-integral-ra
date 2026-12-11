/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part557
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part588
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part726
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part847
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1258
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1261
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1512
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1516
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1623
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1770
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1855
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1940
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1999
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2109
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2126
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2185
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2198
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2239
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2243
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2255
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2257
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2258
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2296
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2297
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2311
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2317
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2327
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2351
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2358
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2382
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2426
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2441
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2442
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2445
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2458
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2462
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2467
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2468
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2468. -/
def lemmas2468 : List CycleCode.ChunkLemma :=
  [⟨7, 0o432341040311340330244102120221031420340434230301411430, 0, 1, 1, 3, [0x01263254710,
    0x10771453260, 0x21313567204, 0x31540765213, 0x40415276304, 0x50413672540], [0, 1, 2, 3, 4,
    5]⟩,
   ⟨8, 0o434213340312443330411414140113322110422141140243443220433132440, 0, 1, 4, 3,
    [0x60370138546, 0x71001652478, 0x80551830746, 0x91164053187, 0xa0467481305, 0xb0608157264,
    0xc1220153846, 0xd0780167453, 0xe0372308546], [0, 1, 2, 3, 4, 5, 6, 7, 1, 0, 8]⟩,
   ⟨8, 0o114332110414343140311144130344334130431331440312414330313431130, 0, 1, 4, 4,
    [0xf1781052364, 0x100783174620, 0x111200046830, 0x120541865203, 0x130648167203,
    0x111200064820, 0x141373648102, 0x151784657120, 0x161374618302], [0, 0, 0, 1, 2, 2, 2, 3, 3,
    4, 5, 5, 5, 6, 7, 8, 2, 2, 2]⟩,
   ⟨8, 0o441341340231314420133441310142131310144433410431142440134414310, 0, 1, 4, 3,
    [0x170658237041, 0x180523857041, 0x191780537214, 0x1a0353078241, 0x1b1413285470,
    0x1c1530827541, 0x1d1300018723, 0x1e0060723158, 0x1f0013076258, 0x110300038210,
    0x201537826501, 0x211782756301], [0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 4, 5, 6, 7, 6, 8, 9, 9, 9, 9,
    10, 11, 10]⟩,
   ⟨8, 0o411334440314131130343411130144234410131313410344344330141121410, 0, 1, 3, 2,
    [0x220306758312, 0x230357028163, 0x241500876325, 0x251431085726, 0x261076523418], [0, 1, 2, 1,
    3, 4]⟩,
   ⟨8, 0o343114430413131440131323110134413310222111320344334230341242430, 0, 1, 3, 4,
    [0x271075240618, 0x281041526078, 0x291780714236, 0x2a0040152678, 0x2b0156041287], [0, 1, 2, 3,
    2, 4]⟩,
   ⟨8, 0o414311340433444140412334340411333140134142110321431330134334210, 0, 1, 2, 4,
    [0x2c0035461708, 0x2d1143507186, 0x2e0336018425, 0x2f1668025314, 0x300265307814,
    0x310013604758, 0x321363048175, 0x330137514086, 0x240400487326], [0, 1, 2, 2, 2, 3, 3, 4, 5,
    6, 0, 7, 1, 4, 8]⟩]

/-- The networks of the lemmas of part 2468 are well formed and occur in no representation. -/
theorem dead2468 : ∀ p ∈ lemmas2468.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas557.map (fun l => (l.n, l.code)),
       lemmas588.map (fun l => (l.n, l.code)),
       lemmas726.map (fun l => (l.n, l.code)),
       lemmas847.map (fun l => (l.n, l.code)),
       lemmas1258.map (fun l => (l.n, l.code)),
       lemmas1261.map (fun l => (l.n, l.code)),
       lemmas1512.map (fun l => (l.n, l.code)),
       lemmas1516.map (fun l => (l.n, l.code)),
       lemmas1540.map (fun l => (l.n, l.code)),
       lemmas1623.map (fun l => (l.n, l.code)),
       lemmas1770.map (fun l => (l.n, l.code)),
       lemmas1855.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1940.map (fun l => (l.n, l.code)),
       lemmas1999.map (fun l => (l.n, l.code)),
       lemmas2109.map (fun l => (l.n, l.code)),
       lemmas2126.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2185.map (fun l => (l.n, l.code)),
       lemmas2198.map (fun l => (l.n, l.code)),
       lemmas2239.map (fun l => (l.n, l.code)),
       lemmas2243.map (fun l => (l.n, l.code)),
       lemmas2255.map (fun l => (l.n, l.code)),
       lemmas2257.map (fun l => (l.n, l.code)),
       lemmas2258.map (fun l => (l.n, l.code)),
       lemmas2296.map (fun l => (l.n, l.code)),
       lemmas2297.map (fun l => (l.n, l.code)),
       lemmas2311.map (fun l => (l.n, l.code)),
       lemmas2317.map (fun l => (l.n, l.code)),
       lemmas2327.map (fun l => (l.n, l.code)),
       lemmas2351.map (fun l => (l.n, l.code)),
       lemmas2358.map (fun l => (l.n, l.code)),
       lemmas2382.map (fun l => (l.n, l.code)),
       lemmas2426.map (fun l => (l.n, l.code)),
       lemmas2441.map (fun l => (l.n, l.code)),
       lemmas2442.map (fun l => (l.n, l.code)),
       lemmas2445.map (fun l => (l.n, l.code)),
       lemmas2458.map (fun l => (l.n, l.code)),
       lemmas2462.map (fun l => (l.n, l.code)),
       lemmas2467.map (fun l => (l.n, l.code))])
    (refs :=
      [(38, 8), (33, 3), (37, 29), (39, 0), (8, 23), (8, 24), (34, 27), (24, 14), (32, 10),
       (39, 1), (29, 11), (32, 11), (16, 10), (23, 10), (3, 27), (39, 2), (21, 21), (12, 5),
       (27, 4), (20, 10), (33, 29), (5, 10), (19, 0), (4, 21), (8, 29), (5, 3), (7, 16), (39, 3),
       (9, 4), (17, 0), (1, 28), (2, 8), (31, 22), (26, 23), (35, 30), (39, 4), (25, 0), (18, 18),
       (0, 30), (39, 6), (36, 22), (6, 29), (14, 27), (11, 1), (10, 28), (15, 14), (30, 30),
       (13, 17), (28, 28), (39, 9), (22, 26), (31, 20)])
    (imports :=
      [(8, 0o243433120212221420131433110424342340431321240413244340411331140),
       (8, 0o344213130432343440324314330114422210221134120343434230113141410),
       (8, 0o243444320122212410311343230441442140213421420334131130132443310),
       (8, 0o134433210113341310432424140343243330141332410423443440221221220),
       (8, 0o333423430114143310432443140421344340213212220123441110143433210),
       (8, 0o243334320222121420434313240423132340144314210344233430131114410),
       (8, 0o332134430424133340234342220111214310341314130434331440143421310),
       (8, 0o341344330332444430431331340134432310112441310334434130134342310),
       (8, 0o411134340324334130241141220221214420333331230444311340134423410),
       (8, 0o144233310431413440123344310134421210222343320443134240133442410),
       (8, 0o414423340413233140131344110324443330244221220213334420133444110),
       (8, 0o441343340311214430432431140313431330144422110413143440134344110),
       (8, 0o321321330312344230324431130113432210212234120331443130134342310),
       (8, 0o431143240433312340433421340413213340432433140413143340122222110),
       (8, 0o123134410443114240211123420413313140344311130434113440144234310),
       (8, 0o334114130414433340311444130113414110343141130344343430113443410),
       (8, 0o144311410333441430244334320413133440143144110331433430141313310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o411343340441333140331441430433431340141431310143343410133441410),
       (8, 0o341443330414144440423331140133444210313413330143433110134343410),
       (8, 0o413121440341413130143443410134311410333243330441144340143433410),
       (8, 0o144333310143334410313444430111333110241333120443341440134431410),
       (8, 0o312341430134443110313442330344434130133443410131444310143443310),
       (8, 0o133441410131423310143443310341441430311443430111241110243441120),
       (8, 0o113434410333414130144233310441443440311344430114121110244341120),
       (8, 0o314114430334411130434314340413114340311144130334133130241111320),
       (8, 0o344131430433114440343114330441113440133313410441111340244113420),
       (8, 0o334321130114143310443344140141334410133213410111431310413433140),
       (8, 0o311441330344311130431441440343344330311431430131143110231431320),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o443112140334144430431443340143314310433111440432443340114433310),
       (8, 0o411144340431133140343441330444411440322413430334344230133442310),
       (8, 0o441143340133341410311341330444313140231431420333434330131431310),
       (8, 0o311443430344143130334411430243344320131414410333443330143131310),
       (7, 0o432431040113430310244302120221043420310344230301331130),
       (8, 0o113143410434443140431113340131114310233441320333411330443113340),
       (6, 0o344130030344100430314004430130014110400314340),
       (8, 0o414341340123344110413314240134433110144433310431434440134144310),
       (8, 0o314413330413144140434334140134443310144114310313434430234344120),
       (8, 0o314343130112344110431444140313132330144431110443443440314414430),
       (8, 0o314134130444433140132344410131314310144342310344331430113434410),
       (8, 0o413432140343321130341143430342443430411331440212212120411441140),
       (8, 0o441313340324143430333441230144134310114113410333444130133414310),
       (8, 0o421313440113133210434341140433333340344114330413333440143434110),
       (8, 0o143334410443131440314333430444133140114314410334334130241314320),
       (8, 0o334314430134434310414434340412334140143144110334342430144333310),
       (8, 0o343141130441344440123233410413311240133433110141423310214333420),
       (8, 0o133343410244134320243143420214134420143413110433314440144413310),
       (8, 0o434414340131134310434344340321341330314114230414331140134434110),
       (8, 0o341113430344314430434411440333214330441134340113143410344121130),
       (8, 0o434133340333441330421444340113313210344341130143443410131434410),
       (8, 0o313444330114314110343343130114444410333433130244134320134443410)])
    (CycleCode.dead_cons dead557 <|
      CycleCode.dead_cons dead588 <|
      CycleCode.dead_cons dead726 <|
      CycleCode.dead_cons dead847 <|
      CycleCode.dead_cons dead1258 <|
      CycleCode.dead_cons dead1261 <|
      CycleCode.dead_cons dead1512 <|
      CycleCode.dead_cons dead1516 <|
      CycleCode.dead_cons dead1540 <|
      CycleCode.dead_cons dead1623 <|
      CycleCode.dead_cons dead1770 <|
      CycleCode.dead_cons dead1855 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1940 <|
      CycleCode.dead_cons dead1999 <|
      CycleCode.dead_cons dead2109 <|
      CycleCode.dead_cons dead2126 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2185 <|
      CycleCode.dead_cons dead2198 <|
      CycleCode.dead_cons dead2239 <|
      CycleCode.dead_cons dead2243 <|
      CycleCode.dead_cons dead2255 <|
      CycleCode.dead_cons dead2257 <|
      CycleCode.dead_cons dead2258 <|
      CycleCode.dead_cons dead2296 <|
      CycleCode.dead_cons dead2297 <|
      CycleCode.dead_cons dead2311 <|
      CycleCode.dead_cons dead2317 <|
      CycleCode.dead_cons dead2327 <|
      CycleCode.dead_cons dead2351 <|
      CycleCode.dead_cons dead2358 <|
      CycleCode.dead_cons dead2382 <|
      CycleCode.dead_cons dead2426 <|
      CycleCode.dead_cons dead2441 <|
      CycleCode.dead_cons dead2442 <|
      CycleCode.dead_cons dead2445 <|
      CycleCode.dead_cons dead2458 <|
      CycleCode.dead_cons dead2462 <|
      CycleCode.dead_cons dead2467 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
