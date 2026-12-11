/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part30
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part589
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part696
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part850
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part988
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part989
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1002
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1003
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1004
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1271
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2190
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2202
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2491
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2503
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2586
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2606
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2607
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2608
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2618
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2636
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2641
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2642
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2643
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2645
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2646
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2646. -/
def lemmas2646 : List CycleCode.ChunkLemma :=
  [⟨8, 0o413324440414133140134313110133334310113214310424333140243133220, 0, 1, 3, 2,
    [0x00351378604, 0x11271365802, 0x20334768150, 0x31003657218, 0x41638162750, 0x51046530218],
    [0, 1, 2, 3, 0, 4, 5]⟩,
   ⟨8, 0o143213110443344440313333430312123130214133120443432140114314410, 0, 1, 3, 4,
    [0x60300058304, 0x71100001785, 0x71300058340, 0x81200035804, 0x70100010386, 0x91300058340,
    0xa0540823576, 0x71300048053], [0, 0, 1, 2, 3, 4, 5, 6, 0, 1, 7, 1, 2, 3]⟩,
   ⟨8, 0o344133130413111440234314120243313320423314440443133240211133420, 0, 1, 1, 2,
    [0xb0678461325, 0xc1565824173, 0xd0131765482, 0xe1037245618, 0xf1415283467, 0x101315628473,
    0x111317568403, 0x121376158430, 0x130628564137, 0x141441687325, 0x151367418352,
    0x160212654837, 0x170242165873, 0x180275143826, 0x191787514362], [0, 1, 2, 3, 4, 5, 6, 7, 8,
    9, 10, 11, 12, 13, 14]⟩,
   ⟨8, 0o441243240214131420343311130441424440133413410423331340121143210, 0, 1, 3, 4,
    [0x70300028341, 0x1a0225367841, 0x71100001683, 0x1b1170465183, 0x71100001583, 0x1c1104312785,
    0x1d1638417250, 0x60100004183, 0x71100041785, 0x1e0557826341, 0x1f0332768514, 0x80400087126,
    0x201146015783, 0x210161570483, 0x220110247583, 0x80200014832], [0, 1, 2, 3, 4, 4, 2, 5, 6, 7,
    8, 2, 2, 7, 8, 7, 7, 7, 7, 9, 10, 2, 2, 11, 12, 13, 14, 11, 14, 15, 15]⟩]

/-- The networks of the lemmas of part 2646 are well formed and occur in no representation. -/
theorem dead2646 : ∀ p ∈ lemmas2646.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas30.map (fun l => (l.n, l.code)),
       lemmas589.map (fun l => (l.n, l.code)),
       lemmas696.map (fun l => (l.n, l.code)),
       lemmas850.map (fun l => (l.n, l.code)),
       lemmas988.map (fun l => (l.n, l.code)),
       lemmas989.map (fun l => (l.n, l.code)),
       lemmas1002.map (fun l => (l.n, l.code)),
       lemmas1003.map (fun l => (l.n, l.code)),
       lemmas1004.map (fun l => (l.n, l.code)),
       lemmas1271.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2190.map (fun l => (l.n, l.code)),
       lemmas2202.map (fun l => (l.n, l.code)),
       lemmas2491.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2503.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2586.map (fun l => (l.n, l.code)),
       lemmas2606.map (fun l => (l.n, l.code)),
       lemmas2607.map (fun l => (l.n, l.code)),
       lemmas2608.map (fun l => (l.n, l.code)),
       lemmas2613.map (fun l => (l.n, l.code)),
       lemmas2618.map (fun l => (l.n, l.code)),
       lemmas2636.map (fun l => (l.n, l.code)),
       lemmas2641.map (fun l => (l.n, l.code)),
       lemmas2642.map (fun l => (l.n, l.code)),
       lemmas2643.map (fun l => (l.n, l.code)),
       lemmas2645.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 31), (5, 3), (27, 0), (9, 1), (17, 15), (4, 11), (16, 6), (10, 5), (21, 4), (14, 0),
       (27, 1), (24, 1), (18, 22), (27, 2), (26, 2), (25, 8), (23, 5), (6, 0), (6, 1), (3, 0),
       (22, 23), (22, 24), (19, 3), (19, 4), (12, 7), (11, 28), (27, 3), (7, 25), (20, 7),
       (2, 12), (15, 7), (13, 0), (8, 5), (8, 6), (1, 5)])
    (imports :=
      [(8, 0o331241130142323310324311430144322210231434420311234330313131130),
       (8, 0o343113230144223410342413430324114430213122220413244140223113120),
       (8, 0o134113310312313330414144140134312110223134320323114230133433210),
       (8, 0o441322440344111430331421430134234310231211320322144330241221220),
       (8, 0o213144420212124120433423140133412310232413320134243310144242310),
       (8, 0o111444210334142130413421340411244140224413120324441230222224220),
       (5, 0o413300040134000110430003340100034310), (5, 0o114400010434000140430004340100044310),
       (5, 0o143400010344000430430003440100044310), (5, 0o114400010334000130430004340100044310),
       (8, 0o111333410344314130314311430231334120123334310443131240144133410),
       (8, 0o243313420122112410132423210131432310243112320433141440442243340),
       (8, 0o331114430432434340112411310334312130432142340424344340144132210),
       (8, 0o213321420313324130344233130412133440224234120241222220144314410),
       (8, 0o132442110433444340331312330214443320344441130132434410214144320),
       (8, 0o432241440324233330133142210212224320241423120131312410443421340),
       (8, 0o413244240332234130121443310134322210222421320324344230124432210),
       (8, 0o441242240342311430322141430211422220114432110422111140421444240),
       (8, 0o443231140132141410424223340224122220241314220241424420411211440),
       (8, 0o141444310341243430423341440113341210324423130234433220133434310),
       (8, 0o411323240124234110244131220212234420143224110343312430324323430),
       (8, 0o411243140342134130422231440224322220122412210433324240314332330),
       (8, 0o413322340144243110412333440223434120124222210222433220133344210),
       (8, 0o431224240414234340132321110423324340243222220224333420124233210),
       (8, 0o434133340323344330322414230214113220143332110443444440134113410),
       (8, 0o442413340343144430424332440421343240213114220433431140134333310),
       (8, 0o311424430424133140421431240411344240113211110444341140143333410),
       (8, 0o213341220311144130141333110243331420413411440341433130124333410),
       (8, 0o341224130313114430412131140343423130344212430434113440114344310),
       (8, 0o134213410134434310113434310434124140332143330423344340144312210),
       (8, 0o413243340144213110311443430114424110413421140433144140133443310),
       (8, 0o124143410413344240434314140123113310144434210333433430144114310),
       (8, 0o131413310142333310112441410443442140313132430423343140133443210),
       (8, 0o324111430331143230413444340211211120433113140441441340143423410),
       (8, 0o141334310242133420443311440134432410432313340444334340133142410)])
    (CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead589 <|
      CycleCode.dead_cons dead696 <|
      CycleCode.dead_cons dead850 <|
      CycleCode.dead_cons dead988 <|
      CycleCode.dead_cons dead989 <|
      CycleCode.dead_cons dead1002 <|
      CycleCode.dead_cons dead1003 <|
      CycleCode.dead_cons dead1004 <|
      CycleCode.dead_cons dead1271 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2190 <|
      CycleCode.dead_cons dead2202 <|
      CycleCode.dead_cons dead2491 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2503 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2586 <|
      CycleCode.dead_cons dead2606 <|
      CycleCode.dead_cons dead2607 <|
      CycleCode.dead_cons dead2608 <|
      CycleCode.dead_cons dead2613 <|
      CycleCode.dead_cons dead2618 <|
      CycleCode.dead_cons dead2636 <|
      CycleCode.dead_cons dead2641 <|
      CycleCode.dead_cons dead2642 <|
      CycleCode.dead_cons dead2643 <|
      CycleCode.dead_cons dead2645 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
