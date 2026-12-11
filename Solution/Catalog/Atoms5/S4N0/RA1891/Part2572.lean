/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part705
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1123
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2066
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2348
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2363
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2378
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2428
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2436
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2556
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2559
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2565
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2567
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2569
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2571
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2572
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2572. -/
def lemmas2572 : List CycleCode.ChunkLemma :=
  [⟨8, 0o434311340134333310141424310324434430334131230211344320133244110, 0, 1, 3, 4,
    [0x00100346180, 0x10534817065, 0x21115470683, 0x31000756138, 0x41404683501, 0x50203654810,
    0x61500871563, 0x60100601384, 0x71400083754, 0x80007103468, 0x91103175486, 0xa0441783506], [0,
    1, 0, 0, 2, 3, 4, 4, 5, 6, 6, 0, 0, 0, 0, 0, 7, 8, 3, 4, 4, 4, 0, 0, 9, 1, 0, 0, 0, 9, 2, 4,
    4, 4, 5, 5, 10, 11, 6]⟩,
   ⟨8, 0o231434420311342330144331110342441430331334430434432340142341310, 0, 1, 4, 3,
    [0x00100275081, 0x80003012758, 0x10527803154, 0x21104731582, 0x31000345028, 0x41407582410,
    0x50202547801, 0xb0031260758, 0x61500830452], [0, 1, 0, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 4, 0, 5,
    6, 5, 5, 6, 6, 5, 5, 7, 7, 8, 8, 8]⟩,
   ⟨8, 0o443112340112324410344133130342412430334134430132212310134344310, 0, 1, 4, 4,
    [0xc1628074135, 0xd0240327815, 0x91130726584, 0xe1135760184, 0x80003724508, 0x00200502813,
    0xf0142506387], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨7, 0o331134030413140340344301130344013430330314430104434310, 0, 1, 3, 2, [0x100205143762,
    0x110030261547, 0x121213450762, 0x131162150374, 0x140542706153], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 2572 are well formed and occur in no representation. -/
theorem dead2572 : ∀ p ∈ lemmas2572.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas705.map (fun l => (l.n, l.code)),
       lemmas1123.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2066.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2348.map (fun l => (l.n, l.code)),
       lemmas2363.map (fun l => (l.n, l.code)),
       lemmas2378.map (fun l => (l.n, l.code)),
       lemmas2428.map (fun l => (l.n, l.code)),
       lemmas2436.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2540.map (fun l => (l.n, l.code)),
       lemmas2556.map (fun l => (l.n, l.code)),
       lemmas2559.map (fun l => (l.n, l.code)),
       lemmas2565.map (fun l => (l.n, l.code)),
       lemmas2567.map (fun l => (l.n, l.code)),
       lemmas2569.map (fun l => (l.n, l.code)),
       lemmas2571.map (fun l => (l.n, l.code))])
    (refs :=
      [(10, 0), (17, 1), (17, 2), (11, 0), (7, 19), (8, 13), (12, 0), (2, 5), (16, 0), (5, 16),
       (9, 20), (13, 5), (17, 3), (14, 2), (1, 16), (15, 1), (17, 4), (6, 8), (3, 0), (0, 11),
       (4, 24)])
    (imports :=
      [(6, 0o343140030341400430313003430410011140300443130),
       (8, 0o313344430144431110423423440113434210343443130324343430141243210),
       (8, 0o331143430142143310334141430432412340443414340333412430143443310),
       (6, 0o431430040133400310431001340430043340100341310),
       (7, 0o414133040131440110444304340334011430230344320103434310),
       (7, 0o443334040134330410134203310144034310430334440104324310),
       (6, 0o334130030143400310344004430130013410300344330),
       (5, 0o114400010434000140430004340100044310),
       (7, 0o133441010134340310443303340341044430310433430401431140),
       (8, 0o314234430443433140133344410431323340121343310144331210143431410),
       (8, 0o441314340143413410133341410433133340444143340214133420333414130),
       (8, 0o331144130441433340333441430223411320434443240314343330113444110),
       (8, 0o141314310331311430431341340421331340244131220414131440331434130),
       (8, 0o434312340433413340311344330111433110424141140432131240133444310),
       (8, 0o312344430314144130342342130322134430133412210324432330144413210),
       (8, 0o434132340433341340314344330444313140214334420312434130131434110),
       (8, 0o413434340141433110442333440313441430113342110314333130133343110),
       (8, 0o431413140341433330133411410333341330142143310443343440213132420),
       (8, 0o331124430413314340341431130314413430434231140414144340144344110),
       (8, 0o144314410444413440113234410313334130344143130344123430143334410),
       (8, 0o443344340131333410332143330414431340331432130144314310133441410)])
    (CycleCode.dead_cons dead705 <|
      CycleCode.dead_cons dead1123 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2066 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2348 <|
      CycleCode.dead_cons dead2363 <|
      CycleCode.dead_cons dead2378 <|
      CycleCode.dead_cons dead2428 <|
      CycleCode.dead_cons dead2436 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2540 <|
      CycleCode.dead_cons dead2556 <|
      CycleCode.dead_cons dead2559 <|
      CycleCode.dead_cons dead2565 <|
      CycleCode.dead_cons dead2567 <|
      CycleCode.dead_cons dead2569 <|
      CycleCode.dead_cons dead2571 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
