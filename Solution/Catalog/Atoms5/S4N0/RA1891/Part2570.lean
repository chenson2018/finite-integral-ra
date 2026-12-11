/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part523
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part644
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part862
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part970
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part971
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part978
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1268
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1407
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1531
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1588
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1598
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1673
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1933
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2160
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2192
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2239
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2246
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2266
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2292
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2306
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2315
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2384
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2389
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2440
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2537
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2556
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2560
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2562
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2569
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2570
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2570. -/
def lemmas2570 : List CycleCode.ChunkLemma :=
  [⟨8, 0o343312430314434430441433140133434410213141320432343140444343340, 0, 1, 3, 3,
    [0x01608465702, 0x10070534628, 0x21107026485, 0x31472684013, 0x40575804631], [0, 1, 2, 3, 2,
    4, 2]⟩,
   ⟨8, 0o122113210443314240141332410341313430434131440133131310124334310, 0, 1, 3, 4,
    [0x51572816350, 0x01404586031, 0x61317238605, 0x71372368150, 0x81648637501, 0x90467483105,
    0xa0110736285], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o314321330231244120222424320414331240314222130411444140134234110, 0, 1, 4, 3,
    [0xb1785642710, 0xc0534876510, 0xd0251472860, 0x00403687041, 0xe1784052731, 0xf0678254031,
    0x100013407258], [0, 1, 2, 3, 4, 5, 6, 3]⟩,
   ⟨8, 0o443311140334413430441443340142134410313141430241142120213413420, 0, 1, 4, 1,
    [0x110638527641, 0x121427683514, 0x130668523741, 0x140270436852, 0x01300728364,
    0x150556820743, 0x161786521740, 0x171563825741], [0, 1, 2, 3, 4, 4, 5, 6, 7]⟩,
   ⟨8, 0o133444410313412330444333140134443410313444330314134130142343110, 0, 1, 3, 4,
    [0x181052037418, 0x191100061485, 0x01507821456, 0x1a0373548210, 0x1b0034205178,
    0x1c1412587034, 0x1d1345028731, 0x1e0327408513, 0x1f1200020843, 0x1f1100001285,
    0x201065102748, 0x1f1300038420, 0x210200473820, 0x221300148207, 0x1f0100034185], [0, 1, 2, 3,
    3, 4, 5, 1, 2, 6, 7, 8, 9, 10, 9, 9, 11, 11, 12, 13, 14]⟩]

/-- The networks of the lemmas of part 2570 are well formed and occur in no representation. -/
theorem dead2570 : ∀ p ∈ lemmas2570.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas523.map (fun l => (l.n, l.code)),
       lemmas644.map (fun l => (l.n, l.code)),
       lemmas862.map (fun l => (l.n, l.code)),
       lemmas970.map (fun l => (l.n, l.code)),
       lemmas971.map (fun l => (l.n, l.code)),
       lemmas978.map (fun l => (l.n, l.code)),
       lemmas1268.map (fun l => (l.n, l.code)),
       lemmas1407.map (fun l => (l.n, l.code)),
       lemmas1531.map (fun l => (l.n, l.code)),
       lemmas1588.map (fun l => (l.n, l.code)),
       lemmas1598.map (fun l => (l.n, l.code)),
       lemmas1673.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1933.map (fun l => (l.n, l.code)),
       lemmas2160.map (fun l => (l.n, l.code)),
       lemmas2192.map (fun l => (l.n, l.code)),
       lemmas2239.map (fun l => (l.n, l.code)),
       lemmas2246.map (fun l => (l.n, l.code)),
       lemmas2266.map (fun l => (l.n, l.code)),
       lemmas2292.map (fun l => (l.n, l.code)),
       lemmas2306.map (fun l => (l.n, l.code)),
       lemmas2315.map (fun l => (l.n, l.code)),
       lemmas2384.map (fun l => (l.n, l.code)),
       lemmas2389.map (fun l => (l.n, l.code)),
       lemmas2440.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2537.map (fun l => (l.n, l.code)),
       lemmas2556.map (fun l => (l.n, l.code)),
       lemmas2560.map (fun l => (l.n, l.code)),
       lemmas2562.map (fun l => (l.n, l.code)),
       lemmas2569.map (fun l => (l.n, l.code))])
    (refs :=
      [(30, 0), (28, 12), (29, 0), (11, 26), (21, 0), (3, 20), (6, 13), (2, 24), (22, 23),
       (9, 20), (1, 20), (17, 18), (23, 4), (13, 2), (4, 5), (4, 6), (4, 7), (10, 23), (9, 16),
       (18, 16), (14, 11), (0, 31), (5, 8), (10, 24), (7, 22), (25, 0), (16, 9), (24, 9), (19, 3),
       (8, 17), (20, 4), (12, 5), (15, 28), (26, 0), (27, 0)])
    (imports :=
      [(7, 0o133441010134340310443303340341044430310433430401431140),
       (8, 0o443331140334433430443113340142134410134343410411312340413114140),
       (7, 0o314443030433440140343104330114043410330443130103414310),
       (8, 0o141432410334432430113431310344244130341343430342344430142321410),
       (8, 0o414333240134344110341434330443434440113331410433443140124343310),
       (8, 0o144112210214314420311144130144114110433131440332114330424413340),
       (8, 0o414311440114122110334414130143334310141114410331243430442131340),
       (8, 0o111442210343114130414331440313343130314414130412133140424334140),
       (8, 0o234214120144143310413314440133424110224113320444433240113144410),
       (8, 0o144314410211322420231314120343131330344131430134233410342114330),
       (8, 0o133114310244333320111323410343414130344131430414333440133244110),
       (8, 0o113144310222132120424333240133412210231414320144333310132341410),
       (8, 0o423121440443243240114343410311313130244224120421431440143434210),
       (8, 0o421242240414341240414331140233324120121434310142433210421331440),
       (8, 0o131442410421333340214311220212341120243434120412332440143133110),
       (8, 0o321433130314423230211341120222444120344341230413232440113444110),
       (8, 0o141144310443323440341211430312413430214431120244222120133144410),
       (8, 0o443341140214311420143443110144234410431433440311144330211421120),
       (8, 0o131412310334314330434141340321344330311134230332111130234431320),
       (8, 0o434443140123211310144444210314243430311424130313144130211421120),
       (8, 0o133434110133444310131443310444343340334341430134444310114434310),
       (8, 0o311444430343434130343441430414343440113443110334344130144433310),
       (8, 0o414133340431344140133334310213311320122333110413433240134332110),
       (8, 0o343434130343411430423313440113243210333343130414133340211123120),
       (8, 0o343434130143441410433143440311143330431343140344411330311411430),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o433144440412313340414333140134412110143434310314134430143343110),
       (8, 0o133414210344431330143413410314344430334143130444344340121134410),
       (8, 0o443311340313144430144333110142433410334114430431432340134344310),
       (8, 0o334141330431434340143414310134411410133443310331344330134143310),
       (8, 0o431143340343344330414411440331313130144434310343441430134134410),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o412311440443433140143332410133433410344143330411333440143344110),
       (6, 0o311340030414400140433001140430034340100443310),
       (6, 0o334130030143400310344004430130013410300344330)])
    (CycleCode.dead_cons dead523 <|
      CycleCode.dead_cons dead644 <|
      CycleCode.dead_cons dead862 <|
      CycleCode.dead_cons dead970 <|
      CycleCode.dead_cons dead971 <|
      CycleCode.dead_cons dead978 <|
      CycleCode.dead_cons dead1268 <|
      CycleCode.dead_cons dead1407 <|
      CycleCode.dead_cons dead1531 <|
      CycleCode.dead_cons dead1588 <|
      CycleCode.dead_cons dead1598 <|
      CycleCode.dead_cons dead1673 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1933 <|
      CycleCode.dead_cons dead2160 <|
      CycleCode.dead_cons dead2192 <|
      CycleCode.dead_cons dead2239 <|
      CycleCode.dead_cons dead2246 <|
      CycleCode.dead_cons dead2266 <|
      CycleCode.dead_cons dead2292 <|
      CycleCode.dead_cons dead2306 <|
      CycleCode.dead_cons dead2315 <|
      CycleCode.dead_cons dead2384 <|
      CycleCode.dead_cons dead2389 <|
      CycleCode.dead_cons dead2440 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2537 <|
      CycleCode.dead_cons dead2556 <|
      CycleCode.dead_cons dead2560 <|
      CycleCode.dead_cons dead2562 <|
      CycleCode.dead_cons dead2569 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
