/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part985
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part986
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part989
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1589
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1749
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1750
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2410
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2459
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2465
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2466
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2491
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2503
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2551
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2558
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2578
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2580
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2588
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2589
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2598
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2606
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2622
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2624
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2626
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2629
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2632
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2633
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2634
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2635
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2636
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2638
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2639
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2641
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2643
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2646
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2647
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2647. -/
def lemmas2647 : List CycleCode.ChunkLemma :=
  [⟨8, 0o134211310111333310433314140443321340141133410441333440233131420, 0, 1, 4, 2,
    [0x00007153248, 0x11628576401, 0x20201254867, 0x31441587206, 0x41000035048, 0x51648652701,
    0x60114507682, 0x70104735682, 0x80416284057, 0x91474281350, 0xa0224765801, 0xb0786042157,
    0xc0070256148, 0x40200074805, 0xd0242716850, 0xe1020731548], [0, 1, 2, 3, 1, 4, 5, 6, 7, 8, 9,
    10, 11, 12, 13, 14, 8, 15, 10, 11, 12, 13, 14, 8, 10, 4, 4]⟩,
   ⟨8, 0o442312340313341430414112140131233110434134340412411340331124130, 0, 1, 1, 3,
    [0xf1362148735, 0x100638416572, 0x111300038627, 0x121784326715, 0x41300028735, 0x131242536810,
    0x141678642153, 0x150784627053, 0x160618427635, 0x171431587264, 0x180225731846,
    0x190216345872, 0x1a1146257183, 0x1b0452081743, 0x1c1472684135, 0x1d1678052634], [0, 1, 2, 3,
    4, 5, 6, 7, 8, 9, 4, 10, 11, 12, 13, 14, 15]⟩,
   ⟨8, 0o123434410214313220143413110113344410433333140314143330243133120, 0, 1, 4, 2,
    [0x80414783026, 0x1e0618235067, 0x1f0658713620, 0x11678264301, 0xa0273642801, 0x201150213687,
    0x210658732061, 0x221658321076, 0x51638427601, 0xb0784037126, 0x230502854316, 0x20201723846,
    0xc0060724138, 0x40200063802, 0x31431286704, 0xd0237614820, 0x41000052038, 0x60113206487,
    0x240063125078, 0x251052031678], [0, 1, 2, 3, 4, 0, 5, 6, 3, 4, 0, 3, 4, 7, 8, 8, 9, 10, 10,
    9, 11, 12, 13, 14, 15, 13, 14, 15, 16, 16, 16, 17, 18, 19]⟩,
   ⟨8, 0o233434420114344310434143140314144330433334140334414330244413320, 0, 1, 2, 3,
    [0x261172401583, 0x270313258704, 0x40200037851, 0x281105721483, 0x290400082365,
    0x2a0024605178, 0x2b0064127538, 0x2c0006741528, 0x2d0407180564, 0x2e0782317504,
    0x2f0251723840, 0x300041530278], [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 2, 11]⟩]

/-- The networks of the lemmas of part 2647 are well formed and occur in no representation. -/
theorem dead2647 : ∀ p ∈ lemmas2647.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas985.map (fun l => (l.n, l.code)),
       lemmas986.map (fun l => (l.n, l.code)),
       lemmas989.map (fun l => (l.n, l.code)),
       lemmas1589.map (fun l => (l.n, l.code)),
       lemmas1749.map (fun l => (l.n, l.code)),
       lemmas1750.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2410.map (fun l => (l.n, l.code)),
       lemmas2459.map (fun l => (l.n, l.code)),
       lemmas2465.map (fun l => (l.n, l.code)),
       lemmas2466.map (fun l => (l.n, l.code)),
       lemmas2491.map (fun l => (l.n, l.code)),
       lemmas2503.map (fun l => (l.n, l.code)),
       lemmas2551.map (fun l => (l.n, l.code)),
       lemmas2558.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2578.map (fun l => (l.n, l.code)),
       lemmas2580.map (fun l => (l.n, l.code)),
       lemmas2588.map (fun l => (l.n, l.code)),
       lemmas2589.map (fun l => (l.n, l.code)),
       lemmas2598.map (fun l => (l.n, l.code)),
       lemmas2606.map (fun l => (l.n, l.code)),
       lemmas2613.map (fun l => (l.n, l.code)),
       lemmas2622.map (fun l => (l.n, l.code)),
       lemmas2624.map (fun l => (l.n, l.code)),
       lemmas2626.map (fun l => (l.n, l.code)),
       lemmas2629.map (fun l => (l.n, l.code)),
       lemmas2632.map (fun l => (l.n, l.code)),
       lemmas2633.map (fun l => (l.n, l.code)),
       lemmas2634.map (fun l => (l.n, l.code)),
       lemmas2635.map (fun l => (l.n, l.code)),
       lemmas2636.map (fun l => (l.n, l.code)),
       lemmas2638.map (fun l => (l.n, l.code)),
       lemmas2639.map (fun l => (l.n, l.code)),
       lemmas2641.map (fun l => (l.n, l.code)),
       lemmas2643.map (fun l => (l.n, l.code)),
       lemmas2646.map (fun l => (l.n, l.code))])
    (refs :=
      [(11, 29), (18, 19), (23, 20), (31, 1), (15, 6), (24, 31), (30, 2), (20, 18), (33, 1),
       (21, 13), (36, 0), (33, 2), (5, 10), (29, 1), (11, 31), (18, 0), (34, 6), (22, 4),
       (10, 13), (3, 4), (12, 13), (17, 13), (12, 0), (8, 11), (9, 7), (27, 4), (36, 1), (1, 5),
       (18, 1), (0, 21), (18, 4), (21, 15), (25, 30), (28, 27), (19, 14), (2, 2), (30, 3),
       (30, 4), (32, 14), (13, 9), (26, 23), (6, 5), (35, 9), (16, 5), (36, 3), (7, 14), (14, 22),
       (17, 9), (4, 23)])
    (imports :=
      [(8, 0o321143430132143210344321330334112430142414310413434440143212110),
       (8, 0o141433310134132410413141340134144110144313310443314440232414420),
       (8, 0o241343320433231440341311330421333440114421210333331130131134310),
       (8, 0o431334140421324340444111240313431430141334110344213430414141440),
       (5, 0o413300040134000110430003340100034310),
       (8, 0o413334440411332140141443110441431440133331410414341340242443120),
       (8, 0o332132430434134340131332310334414330141311310132334410144341310),
       (8, 0o331134430444134340231411420314114330133311110334344330144113310),
       (8, 0o342323130331311430244312320141131410344234430133131410311114330),
       (8, 0o314124430314334130231434120211314320342231130414341440144332110),
       (8, 0o413324440414133140134313110133334310113214310424333140243133220),
       (8, 0o341222130313311430342131130434423440431232340312114330311341130),
       (8, 0o313114330413234140334423130134213310313124330324344130134223210),
       (8, 0o443114340143234410114333410323213130313124230344333130134323410),
       (8, 0o311343230412143140214341120343232130442414440313433430123422110),
       (8, 0o431334440344133330142411410221334420113312210434341140143133310),
       (8, 0o113313410234423120114233310412434140343144130443222440143343410),
       (5, 0o143400010344000430430003440100044310),
       (8, 0o314314430141213110344414430413331440334124130234143320143134310),
       (8, 0o431111240334431330144111310434314440331144330411314340421131140),
       (8, 0o132123410314433330143442110413114440333243130143343310143413410),
       (8, 0o143314410132241410341333330114432410343121130144434410141343410),
       (8, 0o314243130231444120321144330134421210434441340333414330114444310),
       (8, 0o413434140142331110333433430443242340132333410444343340111322410),
       (8, 0o414443340411343140321244130311341230314431130343421130133434410),
       (8, 0o431132440313443330111341110432313140344341330342432430143434410),
       (8, 0o143213110443344440313333430312123130214133120443432140114314410),
       (8, 0o413144140144134110133243410314114330213413120234324120114413310),
       (8, 0o131224310434333340413441340142224110113233410414342140133423110),
       (8, 0o143134210123423410111323210341313130434341440414231340123234110),
       (8, 0o233421420111431310431333140434441340122241310341334230141342410),
       (8, 0o124423110221314220441344240313241430443231140333133430114423310),
       (8, 0o143322210124433410434143240412334340313244130412312140123433110),
       (8, 0o224312420211432220434144140434331340133144310322314330142433210),
       (8, 0o134312210412314340344334130414432440231134120342134330124341410),
       (8, 0o141332310231433420131231310144231310131341410342324330133321410),
       (8, 0o413231440344343130342423430313324430121332110441443240143231410),
       (8, 0o413322340134444110424333340433434240132244310132433310134342310),
       (8, 0o443341340144313410133443410232434320144433310141142410133444410),
       (8, 0o331342430431433340413311340134431110423443340432334240143143310),
       (7, 0o431334040434330340411301340344034130440331440104334410),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o133433110114434310414243140424244140131344210433324340114421310),
       (8, 0o143214410413434440341333130344123430344141430314334430144314110),
       (8, 0o441243240214131420343311130441424440133413410423331340121143210),
       (7, 0o414323040321440130224404220441031240140244410103441410),
       (8, 0o123112310433431240343333330412413440343143130442332440131343410),
       (8, 0o134314410433342340344344330411333440233134120324431330142433210),
       (8, 0o443113440132343410344323330344112430342134430323434430143212210)])
    (CycleCode.dead_cons dead985 <|
      CycleCode.dead_cons dead986 <|
      CycleCode.dead_cons dead989 <|
      CycleCode.dead_cons dead1589 <|
      CycleCode.dead_cons dead1749 <|
      CycleCode.dead_cons dead1750 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2410 <|
      CycleCode.dead_cons dead2459 <|
      CycleCode.dead_cons dead2465 <|
      CycleCode.dead_cons dead2466 <|
      CycleCode.dead_cons dead2491 <|
      CycleCode.dead_cons dead2503 <|
      CycleCode.dead_cons dead2551 <|
      CycleCode.dead_cons dead2558 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2578 <|
      CycleCode.dead_cons dead2580 <|
      CycleCode.dead_cons dead2588 <|
      CycleCode.dead_cons dead2589 <|
      CycleCode.dead_cons dead2598 <|
      CycleCode.dead_cons dead2606 <|
      CycleCode.dead_cons dead2613 <|
      CycleCode.dead_cons dead2622 <|
      CycleCode.dead_cons dead2624 <|
      CycleCode.dead_cons dead2626 <|
      CycleCode.dead_cons dead2629 <|
      CycleCode.dead_cons dead2632 <|
      CycleCode.dead_cons dead2633 <|
      CycleCode.dead_cons dead2634 <|
      CycleCode.dead_cons dead2635 <|
      CycleCode.dead_cons dead2636 <|
      CycleCode.dead_cons dead2638 <|
      CycleCode.dead_cons dead2639 <|
      CycleCode.dead_cons dead2641 <|
      CycleCode.dead_cons dead2643 <|
      CycleCode.dead_cons dead2646 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
