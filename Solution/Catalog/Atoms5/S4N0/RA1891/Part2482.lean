/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1586
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1599
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1612
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1644
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1647
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2086
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2296
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2459
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2469
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2471
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2474
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2477
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2481
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2482
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2482. -/
def lemmas2482 : List CycleCode.ChunkLemma :=
  [⟨8, 0o342411330134314410113412310414344140133133110341144330434133440, 0, 1, 2, 4,
    [0x01500863421, 0x10668147203, 0x21300028765, 0x30781025643, 0x21200065872, 0x20400084361,
    0x40628610543, 0x51425081634, 0x60300428316, 0x71782601534, 0x60300328461, 0x80063254718,
    0x90112346580, 0xa0315628034, 0xb1162543180], [0, 1, 2, 3, 4, 5, 5, 6, 4, 7, 4, 8, 8, 9, 4,
    10, 10, 11, 12, 13, 4, 14, 14]⟩,
   ⟨8, 0o433144140433314340131333310141413310144431410134131410114344310, 0, 1, 3, 4,
    [0xc0220753846, 0x01100672480, 0x21300078054, 0xd1362548107, 0x21100034786, 0xe1110524786,
    0x80204512876, 0xf0052714068, 0x100121564087, 0x20100010683, 0x20400087652, 0x111100532786,
    0x120160425187, 0x131302478516, 0x141016245078], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 8,
    13, 14, 2]⟩,
   ⟨8, 0o331143330111422310434141140433111340341444330413213440132411110, 0, 1, 4, 3,
    [0x120121347085, 0x100140723185, 0x80213704852, 0x131314358702, 0x141002437158], [0, 1, 1, 2,
    3, 4, 4]⟩]

/-- The networks of the lemmas of part 2482 are well formed and occur in no representation. -/
theorem dead2482 : ∀ p ∈ lemmas2482.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1586.map (fun l => (l.n, l.code)),
       lemmas1599.map (fun l => (l.n, l.code)),
       lemmas1612.map (fun l => (l.n, l.code)),
       lemmas1644.map (fun l => (l.n, l.code)),
       lemmas1647.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2086.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2296.map (fun l => (l.n, l.code)),
       lemmas2459.map (fun l => (l.n, l.code)),
       lemmas2469.map (fun l => (l.n, l.code)),
       lemmas2471.map (fun l => (l.n, l.code)),
       lemmas2474.map (fun l => (l.n, l.code)),
       lemmas2477.map (fun l => (l.n, l.code)),
       lemmas2481.map (fun l => (l.n, l.code))])
    (refs :=
      [(9, 0), (13, 0), (5, 5), (2, 1), (3, 2), (1, 20), (7, 0), (11, 8), (15, 0), (10, 18),
       (11, 9), (12, 6), (11, 28), (6, 22), (0, 4), (4, 13), (14, 4), (8, 22), (14, 3), (0, 7),
       (14, 5)])
    (imports :=
      [(6, 0o344130030344100430314004430130014110400314340),
       (8, 0o113334410433123140413433340213433120134313110414243340343344130),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o424311140434143240414334340331134130111114310341431130413311440),
       (8, 0o433431140142321310141343410444342440133331410111234310411433140),
       (8, 0o433441140143111310233443420311443330143413110341141430311443430),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o312344130434411140311342330314434130343441130114134410311443130),
       (8, 0o431331440114433310311341130144134110243341420111334410443413140),
       (8, 0o334144430113344310441334140313313430144431110114433410244334120),
       (8, 0o413443440133111110314433330441143140233414420333141330441313340),
       (8, 0o414313340411433140113414110334431130444143340333344430233144320),
       (8, 0o341114330134344410311341330341414130313131430114431110334443130),
       (8, 0o434113340131143310134444310313411330341114130133443410133441310),
       (8, 0o141133110443143440114331410332413130414314340133432110113344310),
       (8, 0o133134410414332340431413140111414310434331140434341340142144310),
       (8, 0o113434410311144130413133140341441130433313440314411330244343120),
       (6, 0o414330040114400110334004130430034340100344310),
       (8, 0o433411440433131340411333340114443110313111130441334140141343410),
       (8, 0o431441340333114330441141340143343410133411410431113340134433310),
       (8, 0o111413310443333140314331430134443110441134340143334410233341420)])
    (CycleCode.dead_cons dead1586 <|
      CycleCode.dead_cons dead1599 <|
      CycleCode.dead_cons dead1612 <|
      CycleCode.dead_cons dead1644 <|
      CycleCode.dead_cons dead1647 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2086 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2296 <|
      CycleCode.dead_cons dead2459 <|
      CycleCode.dead_cons dead2469 <|
      CycleCode.dead_cons dead2471 <|
      CycleCode.dead_cons dead2474 <|
      CycleCode.dead_cons dead2477 <|
      CycleCode.dead_cons dead2481 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
