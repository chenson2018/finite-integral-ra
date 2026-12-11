/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part477
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part939
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1263
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1413
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1507
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1516
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1583
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1587
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1809
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2037
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2223
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2327
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2352
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2407
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2413
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2454
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2460
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2508
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2510
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2511
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2512
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2512. -/
def lemmas2512 : List CycleCode.ChunkLemma :=
  [⟨8, 0o113344310343441130424113440431133240431444340314411330431111140, 0, 1, 1, 2,
    [0x00073425168, 0x10014605728], [0, 1]⟩,
   ⟨8, 0o111143210433442140431241340434213340331441330123424310122421210, 0, 1, 4, 4,
    [0x21025473618, 0x30471485263, 0x40787632041, 0x51143261587, 0x61658673421, 0x71786742130,
    0x80354678321, 0x91787435621, 0xa0447386512, 0xb0157462183, 0xc0536857421, 0xd1648351762,
    0xe1678346512, 0xf1132145687, 0x100375428361, 0x110226714803, 0x121781367452], [0, 1, 2, 3, 4,
    5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 15]⟩,
   ⟨8, 0o343144230144312410413213440134214110132433310314124330122122110, 0, 1, 4, 4,
    [0x80357438261, 0xc0524853761, 0x21065732418, 0x40783426071, 0xa0473284516, 0xe1638274516,
    0x131023546718, 0x140252347861, 0x151445382716, 0x91783725461, 0xd1678251346, 0x30431785642,
    0x51172641583, 0xb0153746182, 0xf1126175483, 0x161262175843, 0x170451682743, 0x180461587234,
    0x191423587146, 0x100335768241, 0x61658432761, 0x121781243756, 0x1a1678423561, 0x1b0668731452,
    0x110264317802, 0x71784376120, 0x1c0123541687, 0x1d1648265137], [0, 1, 2, 3, 4, 5, 6, 3, 7, 8,
    9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 24, 25, 24, 26, 27]⟩]

/-- The networks of the lemmas of part 2512 are well formed and occur in no representation. -/
theorem dead2512 : ∀ p ∈ lemmas2512.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas477.map (fun l => (l.n, l.code)),
       lemmas939.map (fun l => (l.n, l.code)),
       lemmas1263.map (fun l => (l.n, l.code)),
       lemmas1413.map (fun l => (l.n, l.code)),
       lemmas1507.map (fun l => (l.n, l.code)),
       lemmas1516.map (fun l => (l.n, l.code)),
       lemmas1583.map (fun l => (l.n, l.code)),
       lemmas1587.map (fun l => (l.n, l.code)),
       lemmas1809.map (fun l => (l.n, l.code)),
       lemmas2037.map (fun l => (l.n, l.code)),
       lemmas2223.map (fun l => (l.n, l.code)),
       lemmas2327.map (fun l => (l.n, l.code)),
       lemmas2352.map (fun l => (l.n, l.code)),
       lemmas2407.map (fun l => (l.n, l.code)),
       lemmas2413.map (fun l => (l.n, l.code)),
       lemmas2454.map (fun l => (l.n, l.code)),
       lemmas2460.map (fun l => (l.n, l.code)),
       lemmas2508.map (fun l => (l.n, l.code)),
       lemmas2510.map (fun l => (l.n, l.code)),
       lemmas2511.map (fun l => (l.n, l.code))])
    (refs :=
      [(19, 1), (0, 0), (6, 5), (13, 7), (16, 12), (5, 23), (14, 15), (2, 2), (1, 8), (9, 24),
       (1, 19), (8, 9), (1, 9), (18, 5), (1, 20), (4, 4), (19, 2), (4, 6), (13, 22), (7, 16),
       (1, 21), (1, 22), (3, 1), (12, 6), (11, 15), (18, 6), (15, 24), (17, 30), (10, 4), (17, 9)])
    (imports :=
      [(8, 0o334141130442332340341424430434212440132431310421344340212222220),
       (8, 0o144143210414332440131424110131114310142431310423341440222212220),
       (8, 0o143431110314322430134313110114344310441334140311234430312131130),
       (8, 0o314141130442143140143344410212112420143413110431432440313413330),
       (8, 0o411142440114213110342341130314314430231422120212134320443431140),
       (8, 0o344332130444411440311134430332134130234341320212112320311314130),
       (8, 0o231431220134113310144331310113444410344314130431133440123344310),
       (8, 0o231134320143342310134121410433213340142334310414413440132222110),
       (8, 0o441131240311434430113441110414311140124343110331344230124434310),
       (8, 0o311122330111134110334431130444411340312214430332344130134342310),
       (8, 0o141344310141134410133331410124231310444413240214334420134324110),
       (8, 0o144122310114341410334144130442314340123234410432412240131433310),
       (8, 0o313143330141344110142243410141211410143432410343421430134423410),
       (8, 0o233314420113322310441443140213133420431131140134243310342411330),
       (8, 0o311114330121232110344441230433411440333124330214343320132443110),
       (8, 0o443441140141323410323343430342141230321433430211232220313411130),
       (8, 0o114411310411342140314344130234141120314134330331434130432414340),
       (8, 0o441322340143223410314211430441333140124224410432221240133134310),
       (8, 0o341312230434321440413441340143334110113133410342243130121433410),
       (8, 0o144434110113143410313234130343143130411313440314423130313311130),
       (8, 0o314441230134133110114434310314444130134414110241344320123344410),
       (8, 0o311443330134321110311431330123244110344431230343243430131324410),
       (8, 0o414113340434141140323344330314114230331113130233434320131411310),
       (8, 0o214344120143443110133444410122433310431443240314442330113441110),
       (8, 0o112334410244334120443142440114234410413333140134314110144423310),
       (8, 0o141344410131413410332311330232231320344442330314132430343124130),
       (8, 0o143134310143313410413333440144413110134333410124134310133344210),
       (8, 0o234141320144143310143444410311114430423413140431441240333413330),
       (8, 0o133334410113441310421443140441333240144341410134441410141434310),
       (8, 0o143331410313332430444133140113433410213334120431313140142343310)])
    (CycleCode.dead_cons dead477 <|
      CycleCode.dead_cons dead939 <|
      CycleCode.dead_cons dead1263 <|
      CycleCode.dead_cons dead1413 <|
      CycleCode.dead_cons dead1507 <|
      CycleCode.dead_cons dead1516 <|
      CycleCode.dead_cons dead1583 <|
      CycleCode.dead_cons dead1587 <|
      CycleCode.dead_cons dead1809 <|
      CycleCode.dead_cons dead2037 <|
      CycleCode.dead_cons dead2223 <|
      CycleCode.dead_cons dead2327 <|
      CycleCode.dead_cons dead2352 <|
      CycleCode.dead_cons dead2407 <|
      CycleCode.dead_cons dead2413 <|
      CycleCode.dead_cons dead2454 <|
      CycleCode.dead_cons dead2460 <|
      CycleCode.dead_cons dead2508 <|
      CycleCode.dead_cons dead2510 <|
      CycleCode.dead_cons dead2511 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
