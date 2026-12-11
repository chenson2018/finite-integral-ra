/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1303
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1599
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1612
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1644
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2296
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2339
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2442
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2457
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2459
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2469
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2471
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2472
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2474
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2475
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2478
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2480
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2481
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2481. -/
def lemmas2481 : List CycleCode.ChunkLemma :=
  [⟨8, 0o431331440114433310311341130144134110243341420111334410443413140, 0, 1, 2, 4,
    [0x00781054736, 0x10400083671, 0x21785701463, 0x30300658371, 0x40658710436, 0x50115637480,
    0x61454081763, 0x30300358617, 0x70314758063, 0x81175436180, 0x11300078452, 0x91500876351,
    0xa0783160475, 0x11300058274], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 10, 3, 10, 11, 5, 12, 13,
    10, 7, 10, 9, 0, 1, 2, 3, 4]⟩,
   ⟨8, 0o314442130433431140413134340234443120341443330412314440311341130, 0, 1, 1, 1,
    [0xb0000726308, 0xc0786214503, 0xd1012365748, 0xe0353128046, 0xf1783641275, 0x100174652081,
    0x111668021435, 0x100784216035, 0x120112357684, 0x131618250634, 0x140023647518,
    0x150070641528, 0x160242160835], [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

/-- The networks of the lemmas of part 2481 are well formed and occur in no representation. -/
theorem dead2481 : ∀ p ∈ lemmas2481.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1303.map (fun l => (l.n, l.code)),
       lemmas1599.map (fun l => (l.n, l.code)),
       lemmas1612.map (fun l => (l.n, l.code)),
       lemmas1644.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2296.map (fun l => (l.n, l.code)),
       lemmas2339.map (fun l => (l.n, l.code)),
       lemmas2442.map (fun l => (l.n, l.code)),
       lemmas2457.map (fun l => (l.n, l.code)),
       lemmas2459.map (fun l => (l.n, l.code)),
       lemmas2469.map (fun l => (l.n, l.code)),
       lemmas2471.map (fun l => (l.n, l.code)),
       lemmas2472.map (fun l => (l.n, l.code)),
       lemmas2474.map (fun l => (l.n, l.code)),
       lemmas2475.map (fun l => (l.n, l.code)),
       lemmas2478.map (fun l => (l.n, l.code)),
       lemmas2480.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (4, 5), (11, 8), (5, 0), (3, 2), (10, 18), (1, 20), (11, 9), (12, 6), (6, 0),
       (17, 0), (0, 15), (14, 7), (7, 27), (14, 0), (8, 27), (16, 1), (14, 9), (9, 6), (17, 1),
       (8, 31), (15, 8), (13, 0)])
    (imports :=
      [(8, 0o424311140434143240414334340331134130111114310341431130413311440),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o312344130434411140311342330314434130343441130114134410311443130),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o433431140142321310141343410444342440133331410111234310411433140),
       (8, 0o334144430113344310441334140313313430144431110114433410244334120),
       (8, 0o433441140143111310233443420311443330143413110341141430311443430),
       (8, 0o413443440133111110314433330441143140233414420333141330441313340),
       (8, 0o414313340411433140113414110334431130444143340333344430233144320),
       (6, 0o344130030344100430314004430130014110400314340),
       (8, 0o343231130443131440344133430314123430144314110131314410311314330),
       (6, 0o434120040431200340312004330120011110100222210),
       (8, 0o421121340433413240433131340413413340442243140311113430133342110),
       (8, 0o334123130434342340413244340344314130134233410333424330112434310),
       (8, 0o113334410433123140413433340213433120134313110414243340343344130),
       (8, 0o241143320423431440443431240343313430321443430343343230131331410),
       (8, 0o431414240343424330441331440334143430134141310134234310124314310),
       (8, 0o313444330141132110143143410344441430331413430234314320132441310),
       (8, 0o441231440334443430143321310144424410334343430231434320143244310),
       (8, 0o131443310331244330413441340431341140113423310443441140234433420),
       (8, 0o343434430324144430334333230444144340122314410134434210144312310),
       (8, 0o134214210143311310334434430443123340141134410344143430421311440),
       (8, 0o343442430441433440331413430133441310113441310432343140143143310)])
    (CycleCode.dead_cons dead1303 <|
      CycleCode.dead_cons dead1599 <|
      CycleCode.dead_cons dead1612 <|
      CycleCode.dead_cons dead1644 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2296 <|
      CycleCode.dead_cons dead2339 <|
      CycleCode.dead_cons dead2442 <|
      CycleCode.dead_cons dead2457 <|
      CycleCode.dead_cons dead2459 <|
      CycleCode.dead_cons dead2469 <|
      CycleCode.dead_cons dead2471 <|
      CycleCode.dead_cons dead2472 <|
      CycleCode.dead_cons dead2474 <|
      CycleCode.dead_cons dead2475 <|
      CycleCode.dead_cons dead2478 <|
      CycleCode.dead_cons dead2480 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
