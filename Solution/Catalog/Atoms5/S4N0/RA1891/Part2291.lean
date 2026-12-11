/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part282
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part884
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part927
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1272
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1492
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1502
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1516
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1520
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1523
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1549
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1730
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1897
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1957
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2038
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2076
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2144
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2184
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2189
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2201
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2210
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2214
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2220
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2286
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2288
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2291
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2291. -/
def lemmas2291 : List CycleCode.ChunkLemma :=
  [⟨8, 0o333314430441333340114413410413431140143134110124343410143143210, 0, 1, 4, 2,
    [0x01145106387, 0x10046350178, 0x20334168720, 0x30016405378, 0x40787465031, 0x51608764531,
    0x60678134602, 0x70310748536, 0x81787240136, 0x91117024586, 0xa0100054086, 0xb0648731620,
    0xc1273140862, 0xd1034025768], [0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 8, 11, 4, 5, 7, 12, 13]⟩,
   ⟨8, 0o444133340331434430133434310114411310244343120423344440134344210, 0, 1, 3, 2,
    [0xe0016042358, 0xf0041073658, 0x101260713854, 0x111270126854, 0x121271620854,
    0x130101362485], [0, 0, 1, 2, 3, 4, 5, 5]⟩,
   ⟨8, 0o333314430414434340113433110424134140133143210124344310144313210, 0, 1, 4, 2,
    [0x01164103587, 0x40787634051, 0x70310768453, 0x140276201853, 0x51608736451, 0x151010624738,
    0x161560847135, 0xa0100046083, 0x171516820753, 0x10063540178, 0x30013604578], [0, 1, 2, 3, 4,
    5, 3, 6, 7, 8, 0, 9, 10, 8]⟩,
   ⟨8, 0o141344310241341420111241410443331140344431430334423430131434310, 0, 1, 2, 3,
    [0x181010534278, 0x191013540278], [0, 1]⟩,
   ⟨8, 0o431433340341334330411241440114241110433331140443324340134423410, 0, 1, 3, 2,
    [0x181001423768, 0x191002431768], [0, 1, 1]⟩,
   ⟨8, 0o141124210334144430411341340413314140433211140434433340124433310, 0, 1, 3, 2,
    [0x1a1436482501, 0x191006731458, 0x1b0226354810, 0x181001763458, 0x1c1560854213], [0, 1, 2, 3,
    1, 4]⟩,
   ⟨8, 0o343434430313414430124333110444443240123344410334134230144343310, 0, 1, 4, 3,
    [0x11474682301, 0x1d1532874601, 0x1e1257462810, 0x1f1475486023, 0x200783275604,
    0x210785472601], [0, 1, 2, 3, 4, 2, 5]⟩]

/-- The networks of the lemmas of part 2291 are well formed and occur in no representation. -/
theorem dead2291 : ∀ p ∈ lemmas2291.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas282.map (fun l => (l.n, l.code)),
       lemmas884.map (fun l => (l.n, l.code)),
       lemmas927.map (fun l => (l.n, l.code)),
       lemmas1272.map (fun l => (l.n, l.code)),
       lemmas1492.map (fun l => (l.n, l.code)),
       lemmas1502.map (fun l => (l.n, l.code)),
       lemmas1516.map (fun l => (l.n, l.code)),
       lemmas1520.map (fun l => (l.n, l.code)),
       lemmas1523.map (fun l => (l.n, l.code)),
       lemmas1549.map (fun l => (l.n, l.code)),
       lemmas1730.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1897.map (fun l => (l.n, l.code)),
       lemmas1957.map (fun l => (l.n, l.code)),
       lemmas2038.map (fun l => (l.n, l.code)),
       lemmas2076.map (fun l => (l.n, l.code)),
       lemmas2144.map (fun l => (l.n, l.code)),
       lemmas2184.map (fun l => (l.n, l.code)),
       lemmas2189.map (fun l => (l.n, l.code)),
       lemmas2201.map (fun l => (l.n, l.code)),
       lemmas2210.map (fun l => (l.n, l.code)),
       lemmas2214.map (fun l => (l.n, l.code)),
       lemmas2220.map (fun l => (l.n, l.code)),
       lemmas2286.map (fun l => (l.n, l.code)),
       lemmas2288.map (fun l => (l.n, l.code))])
    (refs :=
      [(23, 11), (16, 21), (6, 2), (5, 21), (20, 26), (20, 25), (7, 3), (13, 11), (19, 1), (2, 5),
       (11, 5), (6, 3), (21, 14), (2, 6), (8, 23), (0, 1), (22, 1), (24, 17), (14, 18), (3, 8),
       (17, 5), (1, 13), (17, 6), (19, 28), (15, 25), (24, 25), (10, 27), (10, 28), (4, 24),
       (16, 23), (18, 19), (24, 30), (9, 11), (12, 26)])
    (imports :=
      [(8, 0o143331410313134430143233110443333440144313410141323410144334410),
       (8, 0o441433340143333410134311410143443310144334410423333440133144210),
       (8, 0o441431340341314430324111430133341210124334310141113210234134420),
       (8, 0o331444230434133340414311340134444110134414310344334330123144410),
       (8, 0o121144210333434230414431340431313140114444310314341130424334140),
       (8, 0o334314130112232310444434140331432430134124310134341310312344330),
       (8, 0o143334110242142420433113440413132340441313140334413430212111320),
       (8, 0o143244310444133440313333430314424130141413110144334410133341410),
       (8, 0o124323410143344210121144410343333230144231410343413430144434410),
       (8, 0o311432430314414130231341120132444310143341310232132420144443310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o134341410142144310343144430411332440311413130331411130244431320),
       (8, 0o434314140334311330412414340343134130342132430434143440411112340),
       (8, 0o341141330311434430213431120314311130432443140411344340134332110),
       (8, 0o314444230434131140424334340111444210231414120344331330121341410),
       (8, 0o444131440134342410344334330144114410134334410331434330142314310),
       (8, 0o334114430413443340411334140323313130341141230334433430143331310),
       (8, 0o444323340123443410342334230314133430144242110333434430133314310),
       (8, 0o434413340431233340334444330214141320443124140333344430133413310),
       (8, 0o144243310434424440121434310431324240123441310413241240134333110),
       (8, 0o314413330443144140214314420143343110243114420413433440134133110),
       (8, 0o141334210321343430314341230211331120432334140414431340123432110),
       (8, 0o321443330313144230312131130433143140344412330433413440134314310),
       (8, 0o421133440433433240331341330214113320344341130443334440143414410),
       (8, 0o123443410334442230111323310344144130312441430313434130142212110),
       (8, 0o324143430133443210131324310431213340442441340313431430143222110),
       (8, 0o332314430411433340113442110214231120143143110344344430143423410),
       (8, 0o141124310433144440142331310413413440233212120234433320134343310),
       (8, 0o314413330434414140123224310314144230143143110333124430434213340),
       (8, 0o143344210143344410142343410443333440133432410314433330124433110),
       (8, 0o314314430444133140134334410311334330344114130434331440143334310),
       (8, 0o341434330114432410413331140233144120334343330444333340132314410),
       (8, 0o141134310142334410344341430434312440331334330414334340434431140),
       (8, 0o131424310144333310341441430334444430433231340414344340133443110)])
    (CycleCode.dead_cons dead282 <|
      CycleCode.dead_cons dead884 <|
      CycleCode.dead_cons dead927 <|
      CycleCode.dead_cons dead1272 <|
      CycleCode.dead_cons dead1492 <|
      CycleCode.dead_cons dead1502 <|
      CycleCode.dead_cons dead1516 <|
      CycleCode.dead_cons dead1520 <|
      CycleCode.dead_cons dead1523 <|
      CycleCode.dead_cons dead1549 <|
      CycleCode.dead_cons dead1730 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1897 <|
      CycleCode.dead_cons dead1957 <|
      CycleCode.dead_cons dead2038 <|
      CycleCode.dead_cons dead2076 <|
      CycleCode.dead_cons dead2144 <|
      CycleCode.dead_cons dead2184 <|
      CycleCode.dead_cons dead2189 <|
      CycleCode.dead_cons dead2201 <|
      CycleCode.dead_cons dead2210 <|
      CycleCode.dead_cons dead2214 <|
      CycleCode.dead_cons dead2220 <|
      CycleCode.dead_cons dead2286 <|
      CycleCode.dead_cons dead2288 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
