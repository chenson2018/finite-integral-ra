/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1193
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2020
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2188
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2284
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2354
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2379
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2401
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2404
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2406
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2422
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2445
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2519
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2541
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2542
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2545
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2548
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2549
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2549. -/
def lemmas2549 : List CycleCode.ChunkLemma :=
  [⟨8, 0o134331410214334320342144130434334440413332340441314140144433410, 0, 1, 3, 3,
    [0x00000064128, 0x11100076182, 0x21200507814, 0x00000146028, 0x31270123864, 0x41402381764,
    0x51423180647, 0x60132761084, 0x70618230647, 0x80120476381, 0x90176042183, 0xa0784170625,
    0xb1160271483, 0xc1523810674, 0xd0164021783, 0xe0325468031, 0xf0628760413, 0x100106417283,
    0x111072640138, 0x121401386274, 0x131160241783], [0, 1, 0, 0, 1, 2, 3, 4, 1, 3, 4, 1, 0, 1, 0,
    1, 3, 5, 1, 3, 5, 1, 6, 7, 8, 9, 10, 11, 9, 10, 2, 12, 13, 14, 12, 13, 14, 15, 15, 16, 17, 18,
    19, 20, 18, 19, 20]⟩]

/-- The networks of the lemmas of part 2549 are well formed and occur in no representation. -/
theorem dead2549 : ∀ p ∈ lemmas2549.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1193.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2020.map (fun l => (l.n, l.code)),
       lemmas2188.map (fun l => (l.n, l.code)),
       lemmas2284.map (fun l => (l.n, l.code)),
       lemmas2354.map (fun l => (l.n, l.code)),
       lemmas2379.map (fun l => (l.n, l.code)),
       lemmas2401.map (fun l => (l.n, l.code)),
       lemmas2404.map (fun l => (l.n, l.code)),
       lemmas2406.map (fun l => (l.n, l.code)),
       lemmas2422.map (fun l => (l.n, l.code)),
       lemmas2445.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2519.map (fun l => (l.n, l.code)),
       lemmas2540.map (fun l => (l.n, l.code)),
       lemmas2541.map (fun l => (l.n, l.code)),
       lemmas2542.map (fun l => (l.n, l.code)),
       lemmas2545.map (fun l => (l.n, l.code)),
       lemmas2548.map (fun l => (l.n, l.code))])
    (refs :=
      [(14, 0), (1, 5), (12, 0), (0, 7), (2, 22), (7, 1), (3, 27), (8, 4), (15, 17), (9, 22),
       (4, 27), (11, 12), (8, 6), (17, 1), (6, 4), (13, 18), (16, 9), (18, 0), (10, 6), (5, 0)])
    (imports :=
      [(6, 0o431430040133400310431001340430043340100341310),
       (5, 0o114400010434000140430004340100044310),
       (6, 0o343140030341400430313003430410011140300443130),
       (8, 0o314411330134434110314434330314444130133144110331344330134343310),
       (8, 0o344133430313444430214334120413313140143344110133433410144333310),
       (8, 0o334344430114334310414314140431134140343434330114331410344113130),
       (8, 0o434131440334433330114444310344114130134344410331344330143414310),
       (8, 0o341134130313441430443331140344313430434343440114434310411334140),
       (8, 0o433344440344331330414143440131134110443434340114311410341413130),
       (8, 0o144313310413344440341334130341433430444131440313431430134344110),
       (8, 0o134344110443133340113414410413333140444413140324343430213134220),
       (8, 0o341411330331444430434331340134441310341144330331434430134341310),
       (8, 0o333344430114343310443133140141334410334433430114411310343334130),
       (8, 0o143314410334444430414333340434434140131144310334434330144341310),
       (8, 0o233444420321441330113443210444341140323443430314444230141433110),
       (8, 0o433434440143132310144133410413443440313314130444313140142343410),
       (8, 0o431443340131344310443141340143141410333433430443413340234413420),
       (8, 0o413314440443333140134313410433333340144134310144333410243134420),
       (8, 0o144333410144313410233434420331334330411333340443141140343331430),
       (8, 0o341413330341344430434331440333341330141134310443433440234331420)])
    (CycleCode.dead_cons dead1193 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2020 <|
      CycleCode.dead_cons dead2188 <|
      CycleCode.dead_cons dead2284 <|
      CycleCode.dead_cons dead2354 <|
      CycleCode.dead_cons dead2379 <|
      CycleCode.dead_cons dead2401 <|
      CycleCode.dead_cons dead2404 <|
      CycleCode.dead_cons dead2406 <|
      CycleCode.dead_cons dead2422 <|
      CycleCode.dead_cons dead2445 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2519 <|
      CycleCode.dead_cons dead2540 <|
      CycleCode.dead_cons dead2541 <|
      CycleCode.dead_cons dead2542 <|
      CycleCode.dead_cons dead2545 <|
      CycleCode.dead_cons dead2548 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
