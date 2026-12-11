/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part96
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part261
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part530
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part643
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part854
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part974
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part975
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part977
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1269
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1318
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1371
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1636
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1701
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1958
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1998
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2156
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2188
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2190
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2200
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2207
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2208
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2229
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2265
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2270
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2350
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2410
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2432
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2493
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2577
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2578
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2586
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2590
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2592
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2593
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2593. -/
def lemmas2593 : List CycleCode.ChunkLemma :=
  [⟨8, 0o311434430441443140241341420132441410133341310314432330143443110, 0, 1, 3, 2,
    [0x01447683510, 0x11400086420, 0x21785136074, 0x31100742086], [0, 1, 2, 3]⟩,
   ⟨8, 0o441344340144233410433341440313134330444423140234333420133414310, 0, 1, 2, 4,
    [0x41784370156, 0x50786015374, 0x60786531704, 0x70115304786, 0x81264052817, 0x91200073865,
    0xa1440182365, 0xb0786351704, 0xc0367318054, 0xd0101042685], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
    7]⟩,
   ⟨8, 0o413344340214133120144333110231234420134414310334331330133324310, 0, 1, 2, 3,
    [0xe0783265710, 0x90200027841, 0xf0537850162, 0x101780316275, 0x110206132857, 0x121412683057,
    0x130213062857, 0x140352638701, 0x151516830275], [0, 0, 0, 1, 2, 2, 1, 3, 4, 3, 4, 3, 5, 6, 5,
    6, 5, 7, 8, 7]⟩,
   ⟨8, 0o141143310443114440333431430414213340134413110443144340134324410, 0, 1, 2, 3,
    [0x161431584270, 0x171027164058, 0x181367508132, 0x191337268501, 0x1a0270153842,
    0x1b0100061285, 0x1c1110437285, 0x1d0370518324, 0x1e0123167085, 0x1f1161023785,
    0x200335108742, 0x210341058723, 0x220070134258], [0, 1, 2, 3, 4, 4, 5, 6, 5, 7, 7, 8, 9, 8,
    10, 9, 11, 5, 12, 5, 5]⟩,
   ⟨8, 0o341322430331214430412231340424331140134222210422124340144334210, 0, 1, 3, 3,
    [0x190435681074, 0x90000006148], [0, 1, 0]⟩,
   ⟨8, 0o323412130313414230114343110333243130143144310432133440314423330, 0, 1, 4, 4,
    [0x191435287016, 0x231781460523, 0x241251046823, 0x91000002768, 0x250261405823], [0, 1, 2, 3,
    4]⟩,
   ⟨8, 0o241143320112432410433331140433312340414443340413333140132334110, 0, 1, 3, 4,
    [0x261506845231, 0x11100001287], [0, 1]⟩,
   ⟨8, 0o414333440231443120131234310333131330424341340213423220143314110, 0, 1, 4, 4,
    [0x271237506841, 0x280261237840], [0, 1, 0]⟩,
   ⟨8, 0o323414330314434230114233110321144130311144230434321140334311330, 0, 1, 4, 4,
    [0x1b1200027830, 0x1b0400082631, 0x291306738215, 0x2a0678103624, 0x2b0618607324,
    0x2c0202356817, 0x2d0786532071, 0x280225176803, 0x2e1146015387, 0x2f0061053478,
    0x300105461387], [0, 0, 1, 2, 3, 2, 4, 2, 5, 6, 5, 6, 7, 8, 9, 10, 7]⟩]

/-- The networks of the lemmas of part 2593 are well formed and occur in no representation. -/
theorem dead2593 : ∀ p ∈ lemmas2593.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas96.map (fun l => (l.n, l.code)),
       lemmas261.map (fun l => (l.n, l.code)),
       lemmas530.map (fun l => (l.n, l.code)),
       lemmas643.map (fun l => (l.n, l.code)),
       lemmas854.map (fun l => (l.n, l.code)),
       lemmas974.map (fun l => (l.n, l.code)),
       lemmas975.map (fun l => (l.n, l.code)),
       lemmas977.map (fun l => (l.n, l.code)),
       lemmas1269.map (fun l => (l.n, l.code)),
       lemmas1318.map (fun l => (l.n, l.code)),
       lemmas1371.map (fun l => (l.n, l.code)),
       lemmas1613.map (fun l => (l.n, l.code)),
       lemmas1636.map (fun l => (l.n, l.code)),
       lemmas1701.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1958.map (fun l => (l.n, l.code)),
       lemmas1998.map (fun l => (l.n, l.code)),
       lemmas2156.map (fun l => (l.n, l.code)),
       lemmas2188.map (fun l => (l.n, l.code)),
       lemmas2190.map (fun l => (l.n, l.code)),
       lemmas2200.map (fun l => (l.n, l.code)),
       lemmas2207.map (fun l => (l.n, l.code)),
       lemmas2208.map (fun l => (l.n, l.code)),
       lemmas2229.map (fun l => (l.n, l.code)),
       lemmas2265.map (fun l => (l.n, l.code)),
       lemmas2270.map (fun l => (l.n, l.code)),
       lemmas2350.map (fun l => (l.n, l.code)),
       lemmas2410.map (fun l => (l.n, l.code)),
       lemmas2432.map (fun l => (l.n, l.code)),
       lemmas2493.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2577.map (fun l => (l.n, l.code)),
       lemmas2578.map (fun l => (l.n, l.code)),
       lemmas2586.map (fun l => (l.n, l.code)),
       lemmas2590.map (fun l => (l.n, l.code)),
       lemmas2592.map (fun l => (l.n, l.code))])
    (refs :=
      [(23, 28), (30, 0), (36, 2), (34, 0), (12, 2), (8, 7), (18, 13), (19, 4), (7, 2), (31, 6),
       (3, 2), (28, 9), (36, 3), (9, 7), (17, 8), (15, 2), (10, 19), (2, 21), (36, 4), (1, 28),
       (16, 26), (1, 29), (29, 11), (6, 24), (20, 24), (36, 7), (33, 10), (14, 5), (22, 17),
       (21, 6), (13, 3), (0, 21), (27, 6), (32, 11), (4, 15), (24, 1), (11, 13), (11, 16),
       (36, 8), (25, 30), (36, 5), (33, 7), (35, 21), (35, 22), (26, 6), (33, 8), (5, 6), (5, 7),
       (5, 8)])
    (imports :=
      [(8, 0o134122310413133340313344130142413110344213430432332440133444310),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o122343110433312240431322340143133310443431440333133430112213310),
       (6, 0o143340010433300440143003310440033440100433410),
       (8, 0o411231440411433140433431140433321340134343310441343340143334410),
       (8, 0o324113330331444230144314310344311430344144430333434430134134310),
       (8, 0o141412310143434410334441430434343340413144340312344130134433110),
       (8, 0o341344330344441430433141440132334310134443310244412320131434410),
       (8, 0o341214330131441410342141330434321440123142310344414230331433430),
       (5, 0o413300040134000110430003340100034310),
       (8, 0o144143310124343410323444230114314210324433130343444230133434410),
       (8, 0o311412430413434140343431130344443430413143440312344130144343110),
       (8, 0o443331440343341430414333440413333140214334120411433140441334140),
       (7, 0o132343010133240310143402310223033420310423230103443110),
       (8, 0o212213220144334110144332410243324420133134410433333340124333310),
       (8, 0o344434130113444410223214120332443230133343310334422330114143310),
       (8, 0o214221220314444130431434140443424340132241410331443330124342310),
       (8, 0o314323330341124130333344430114331310244213120213234420134434110),
       (8, 0o444414340121433410234234220222141320334144230444322340133314410),
       (8, 0o313333430441243140332333430112431310244322120213432420143344110),
       (8, 0o424213340112433210424334140434322240123144310343334230133333410),
       (8, 0o444143440134132410322124330314314230444412140333314430142234310),
       (8, 0o442311340343341430144342410311233430112134110331431130431422340),
       (8, 0o331134130411432340131341110333211330243341320424333440112423210),
       (8, 0o133314110341413330413443440213331120431143140434143340113431310),
       (8, 0o114343410312344130114334110333132130124434310433433240144314310),
       (8, 0o334121430134224310433444340313314330141223110141243410144431410),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o134434310234324320311444330111444110323331130344241230134443410),
       (8, 0o343214130312442430413333140334422130144143310144434410112344410),
       (8, 0o141444310331423430131341310141441310324441430234231220133444310),
       (8, 0o131412310134443310334241330133444310124144310232423220133444310),
       (8, 0o334214130431433340133444310232421320144143310144342410113444410),
       (8, 0o423111440143343210323443430143313210244133420411443440143434110),
       (8, 0o331144230142432310344431430413412440133444110344343330122343410),
       (8, 0o331344130414433340121441110343434230344441430314343430113444110),
       (8, 0o431413140441333340233441420134441310134133310443344340113444410),
       (8, 0o114314310333444130214334320443333140341144430334433430134331310),
       (7, 0o411324040311430130343401130444031440330243430104344310),
       (8, 0o443124240133434410421123340431113240143241310434311440424213340),
       (8, 0o441433340223431420434311240313443330344344130443333440131144410),
       (8, 0o341344430434344440311321330141134110433431440334431330244213320),
       (8, 0o143431310441132440313413430143141110433313440411343340232113120),
       (8, 0o433414140141133310434413440313141330413114140334343130213113320),
       (8, 0o313443330344341130142143410312244430133432110413412340431423140),
       (8, 0o142341410344433430143222410314134430314443130331324130443214340),
       (8, 0o111144410344314130441341440213314420112431110334133130144432310),
       (8, 0o343413330321144430311343230112141110344111130333432430134414310),
       (8, 0o314314330132142110113334310341332130144113410444431440132334410)])
    (CycleCode.dead_cons dead96 <|
      CycleCode.dead_cons dead261 <|
      CycleCode.dead_cons dead530 <|
      CycleCode.dead_cons dead643 <|
      CycleCode.dead_cons dead854 <|
      CycleCode.dead_cons dead974 <|
      CycleCode.dead_cons dead975 <|
      CycleCode.dead_cons dead977 <|
      CycleCode.dead_cons dead1269 <|
      CycleCode.dead_cons dead1318 <|
      CycleCode.dead_cons dead1371 <|
      CycleCode.dead_cons dead1613 <|
      CycleCode.dead_cons dead1636 <|
      CycleCode.dead_cons dead1701 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1958 <|
      CycleCode.dead_cons dead1998 <|
      CycleCode.dead_cons dead2156 <|
      CycleCode.dead_cons dead2188 <|
      CycleCode.dead_cons dead2190 <|
      CycleCode.dead_cons dead2200 <|
      CycleCode.dead_cons dead2207 <|
      CycleCode.dead_cons dead2208 <|
      CycleCode.dead_cons dead2229 <|
      CycleCode.dead_cons dead2265 <|
      CycleCode.dead_cons dead2270 <|
      CycleCode.dead_cons dead2350 <|
      CycleCode.dead_cons dead2410 <|
      CycleCode.dead_cons dead2432 <|
      CycleCode.dead_cons dead2493 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2577 <|
      CycleCode.dead_cons dead2578 <|
      CycleCode.dead_cons dead2586 <|
      CycleCode.dead_cons dead2590 <|
      CycleCode.dead_cons dead2592 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
