/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1913
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2378
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2425
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2508
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2572
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2582
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2584
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2605
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2609
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2611
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2612
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2612. -/
def lemmas2612 : List CycleCode.ChunkLemma :=
  [⟨8, 0o233313420311314330411243140434331140423131340443124240144433410, 0, 1, 3, 3,
    [0x00200041872, 0x10070165428, 0x21400084710, 0x21100027584, 0x30608745201, 0x41360148725,
    0x50300068452, 0x61200472801, 0x71781345027, 0x81200064852], [0, 1, 2, 3, 4, 5, 2, 6, 7, 8, 2,
    2, 2, 7, 7, 7, 9, 7]⟩,
   ⟨6, 0o413340040334100130134003310430034340300414330, 0, 1, 4, 4, [0x91505632140,
    0xa0403561240, 0xb1205231640, 0xc0503615240, 0x30302316504], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 2612 are well formed and occur in no representation. -/
theorem dead2612 : ∀ p ∈ lemmas2612.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1913.map (fun l => (l.n, l.code)),
       lemmas2378.map (fun l => (l.n, l.code)),
       lemmas2425.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2508.map (fun l => (l.n, l.code)),
       lemmas2572.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2582.map (fun l => (l.n, l.code)),
       lemmas2584.map (fun l => (l.n, l.code)),
       lemmas2605.map (fun l => (l.n, l.code)),
       lemmas2609.map (fun l => (l.n, l.code)),
       lemmas2611.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 10), (1, 6), (0, 5), (12, 0), (3, 23), (7, 6), (10, 0), (5, 11), (4, 0), (9, 6),
       (11, 0), (2, 19), (6, 3)])
    (imports :=
      [(6, 0o313440030413300140334003130410043340100434110),
       (8, 0o432331440144343310124432410313434230413334140341443130143343410),
       (5, 0o114400010434000140430004340100044310),
       (7, 0o143333010331430430433403340142031310440343440103342410),
       (8, 0o311324430144333110344321430344334430344234430144334410143234410),
       (5, 0o413300040134000110430003340100034310),
       (6, 0o443430040113400410333003130440043340100343410),
       (8, 0o413443340232134120314343330344442130314414430333334130134444310),
       (5, 0o114400010334000130430004340100044310),
       (7, 0o114433010413130140144304110344043430340314430103334410),
       (7, 0o133134010333440330411403340443013140330341430104443310),
       (7, 0o414133040131440110444304340334011430230344320103434310),
       (7, 0o331134030413140340344301130344013430330314430104434310)])
    (CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1913 <|
      CycleCode.dead_cons dead2378 <|
      CycleCode.dead_cons dead2425 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2508 <|
      CycleCode.dead_cons dead2572 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2582 <|
      CycleCode.dead_cons dead2584 <|
      CycleCode.dead_cons dead2605 <|
      CycleCode.dead_cons dead2609 <|
      CycleCode.dead_cons dead2611 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
