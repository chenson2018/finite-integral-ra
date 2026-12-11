/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2453
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2460
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2466
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2470
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2471
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2472
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2475
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2478
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2479
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2487
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2488
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2488. -/
def lemmas2488 : List CycleCode.ChunkLemma :=
  [⟨8, 0o441433340331344430214331320441341140113334410443431140234333420, 0, 1, 4, 2,
    [0x01074163208, 0x10435480762, 0x21400086274, 0x30132617480, 0x40502876135, 0x51463287045,
    0x61072031468, 0x70017360258, 0x80445180732, 0x91562807413, 0xa1161073482, 0xb0026473108,
    0xc1781706235, 0xd0147103286, 0xe1020314768], [0, 0, 1, 2, 3, 4, 2, 3, 5, 6, 7, 8, 9, 2, 10,
    9, 2, 10, 11, 12, 13, 14]⟩]

/-- The networks of the lemmas of part 2488 are well formed and occur in no representation. -/
theorem dead2488 : ∀ p ∈ lemmas2488.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2453.map (fun l => (l.n, l.code)),
       lemmas2460.map (fun l => (l.n, l.code)),
       lemmas2466.map (fun l => (l.n, l.code)),
       lemmas2470.map (fun l => (l.n, l.code)),
       lemmas2471.map (fun l => (l.n, l.code)),
       lemmas2472.map (fun l => (l.n, l.code)),
       lemmas2475.map (fun l => (l.n, l.code)),
       lemmas2478.map (fun l => (l.n, l.code)),
       lemmas2479.map (fun l => (l.n, l.code)),
       lemmas2487.map (fun l => (l.n, l.code))])
    (refs :=
      [(9, 0), (4, 2), (0, 5), (4, 1), (1, 15), (10, 0), (7, 2), (8, 3), (3, 10), (5, 15),
       (2, 18), (9, 1), (5, 22), (6, 5), (2, 17)])
    (imports :=
      [(8, 0o143344410143341410313223430143133110144433410314423430341214130),
       (8, 0o143341110213434420331343130411133340344441130431331440314414330),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o111443310343414130443241440312243430113443110333122130434423340),
       (8, 0o443423340133414410112333310434443140413242340133134110134343310),
       (8, 0o141334410143431410143331410133133410413343340444333140241313420),
       (8, 0o443413440313341430424333140131443210132134310433431340141342310),
       (8, 0o314243230443343140131144410433123340434431340413413340123414110),
       (8, 0o211314420333414130223141320434133240334143330434114340144414310),
       (8, 0o413343140134331110314233330442434140143434410133322410111343310),
       (8, 0o333142430241123320444333440311411430331414130432231340143341310),
       (8, 0o343144230341441430141313410433311440133441310224433320421133240),
       (8, 0o213124120423314140434333240334413330414234340134134110114344310),
       (8, 0o113444310334334130214243320344444130131434410234324320134441310),
       (8, 0o313344230424433140133133210143234310141443410344313430123321410)])
    (CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2453 <|
      CycleCode.dead_cons dead2460 <|
      CycleCode.dead_cons dead2466 <|
      CycleCode.dead_cons dead2470 <|
      CycleCode.dead_cons dead2471 <|
      CycleCode.dead_cons dead2472 <|
      CycleCode.dead_cons dead2475 <|
      CycleCode.dead_cons dead2478 <|
      CycleCode.dead_cons dead2479 <|
      CycleCode.dead_cons dead2487 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
