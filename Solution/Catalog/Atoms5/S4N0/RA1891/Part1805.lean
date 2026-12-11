/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part128
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part163
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part167
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1318
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1320
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1739
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1774
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1780
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1785
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1786
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1789
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1790
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1791
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1793
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1803
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1804
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1805
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1805. -/
def lemmas1805 : List CycleCode.ChunkLemma :=
  [⟨7, 0o224124020141340210144404410143011410330234430104443310, 0, 1, 2, 3, [0x01256143720,
    0x10617356204, 0x21220561743, 0x31061254037, 0x40510725634, 0x51535721640, 0x61556721034,
    0x71351267034, 0x81212506743], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨8, 0o141243210243124420411341440114323110433411140443234340124433410, 0, 1, 3, 2,
    [0x91432587610, 0xa1576835210, 0xb0242753810, 0xc0043705218, 0xd0120457381, 0xe1002514738,
    0xf0353708124, 0x100357018342, 0x110782651043, 0x121175632481, 0x131205341827, 0x141784017532,
    0x150410385472, 0x160628405613, 0x171354108732, 0x180046271038, 0x191053427018,
    0x1a0540837125], [0, 1, 2, 3, 4, 5, 4, 6, 7, 6, 7, 8, 9, 10, 11, 12, 13, 14, 12, 15, 16, 17,
    16]⟩]

/-- The networks of the lemmas of part 1805 are well formed and occur in no representation. -/
theorem dead1805 : ∀ p ∈ lemmas1805.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas128.map (fun l => (l.n, l.code)),
       lemmas163.map (fun l => (l.n, l.code)),
       lemmas167.map (fun l => (l.n, l.code)),
       lemmas1318.map (fun l => (l.n, l.code)),
       lemmas1320.map (fun l => (l.n, l.code)),
       lemmas1739.map (fun l => (l.n, l.code)),
       lemmas1774.map (fun l => (l.n, l.code)),
       lemmas1780.map (fun l => (l.n, l.code)),
       lemmas1785.map (fun l => (l.n, l.code)),
       lemmas1786.map (fun l => (l.n, l.code)),
       lemmas1789.map (fun l => (l.n, l.code)),
       lemmas1790.map (fun l => (l.n, l.code)),
       lemmas1791.map (fun l => (l.n, l.code)),
       lemmas1793.map (fun l => (l.n, l.code)),
       lemmas1803.map (fun l => (l.n, l.code)),
       lemmas1804.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 31), (10, 1), (14, 0), (11, 6), (14, 1), (15, 0), (9, 29), (6, 24), (13, 6), (1, 0),
       (1, 1), (0, 19), (5, 14), (4, 30), (15, 2), (11, 16), (11, 17), (13, 0), (1, 18), (10, 0),
       (9, 31), (10, 3), (11, 18), (7, 3), (2, 13), (3, 16), (12, 8)])
    (imports :=
      [(8, 0o241311320223113420334411230133333310114114310221143120433134240),
       (8, 0o343231430112224410441313140214122420142321110341234430444112440),
       (8, 0o411423140331234130242131320212341420433222140313312330114333110),
       (8, 0o212233220443134140134122410133223310313314330423313140124223210),
       (8, 0o133324410234434320241143320111434410241241120424311440144441210),
       (8, 0o311331430314213130242321120413434440231322120231133320343241330),
       (8, 0o231433120112332310242411120441342440133332410433341340112133310),
       (8, 0o412133140424133140124132210133214210243314320433313440113323310),
       (8, 0o441243340141231410323131430323421230123423210343313230131343410),
       (8, 0o311244430113133110432431140142423310142412410234342420143342310),
       (8, 0o142334210442123440141242410134432410143311310334224430123443310),
       (8, 0o114144310414144140421324140133414210233411320234433320134243310),
       (8, 0o113414410231432120244333320441341440133144410414331340242333120),
       (8, 0o411444440342331130411441440413342140233431120134343310241433320),
       (8, 0o331424430131333310433141340344241330113233410214314120143423110),
       (8, 0o144131410232341420223414320314312230241333120441444440141131410),
       (8, 0o443114140233214420133343310234413320214123320144134110114444410),
       (8, 0o413231240114414110224433120344124230143344410331144430124313310),
       (8, 0o312314430211344120413422140312431130133133110134442310244243320),
       (8, 0o344143230134113410142324310321114430234412220323131330323214230),
       (8, 0o242412320431311440123432310444341240323133430112144210331333130),
       (8, 0o132343410334324330211242320142434110441431440113222410444441140),
       (8, 0o414114440431122140344414330441311440231114420234241320342131330),
       (8, 0o343131130343111430124433410424313240123314210231144220311333330),
       (8, 0o411431440112433110444441140322342430132344210331342330243432320),
       (8, 0o131334410132442310114331310333332130244344320144433410242334420),
       (8, 0o341141430332144430212431320234112120344412330431444440144314310)])
    (CycleCode.dead_cons dead128 <|
      CycleCode.dead_cons dead163 <|
      CycleCode.dead_cons dead167 <|
      CycleCode.dead_cons dead1318 <|
      CycleCode.dead_cons dead1320 <|
      CycleCode.dead_cons dead1739 <|
      CycleCode.dead_cons dead1774 <|
      CycleCode.dead_cons dead1780 <|
      CycleCode.dead_cons dead1785 <|
      CycleCode.dead_cons dead1786 <|
      CycleCode.dead_cons dead1789 <|
      CycleCode.dead_cons dead1790 <|
      CycleCode.dead_cons dead1791 <|
      CycleCode.dead_cons dead1793 <|
      CycleCode.dead_cons dead1803 <|
      CycleCode.dead_cons dead1804 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
