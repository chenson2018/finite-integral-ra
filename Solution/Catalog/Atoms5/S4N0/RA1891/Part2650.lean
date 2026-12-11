/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part986
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part991
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1270
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2567
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2606
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2621
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2622
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2643
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2647
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2649
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2650
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2650. -/
def lemmas2650 : List CycleCode.ChunkLemma :=
  [⟨8, 0o412311340141314110224342420243131220231134420331133330434411340, 0, 1, 1, 4,
    [0x01678425061, 0x10042671058, 0x21200002856, 0x30502817563, 0x40300008461, 0x51001465728,
    0x61572851036, 0x70784057261, 0x81668172540, 0x91784706521, 0xa1608427516, 0xb1305728416], [0,
    1, 2, 3, 4, 5, 6, 4, 7, 8, 9, 10, 11]⟩]

/-- The networks of the lemmas of part 2650 are well formed and occur in no representation. -/
theorem dead2650 : ∀ p ∈ lemmas2650.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas986.map (fun l => (l.n, l.code)),
       lemmas991.map (fun l => (l.n, l.code)),
       lemmas1270.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2567.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2606.map (fun l => (l.n, l.code)),
       lemmas2621.map (fun l => (l.n, l.code)),
       lemmas2622.map (fun l => (l.n, l.code)),
       lemmas2643.map (fun l => (l.n, l.code)),
       lemmas2647.map (fun l => (l.n, l.code)),
       lemmas2649.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 8), (10, 1), (5, 6), (0, 6), (3, 5), (11, 0), (1, 9), (8, 29), (6, 16), (9, 5), (4, 2),
       (7, 1)])
    (imports :=
      [(8, 0o221143120411133240321341130344411230314411430333334130113444310),
       (8, 0o442312340313341430414112140131233110434134340412411340331124130),
       (5, 0o413300040134000110430003340100034310),
       (8, 0o314344130131432110441244340131331410143441310124321410112433210),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o313344130414143140322333130134134210133412310134434310113313310),
       (8, 0o131144310134424310331321330432114340341441330134232410134211310),
       (8, 0o311234430122443110433441240141322310141343410334441430143431310),
       (8, 0o113413310314441130144433110112444410334144130233442320131344310),
       (8, 0o421144340213234220431111140334313330141421310344314430434131440),
       (8, 0o114433310441433140322434430134441210113342310413344140133343110),
       (8, 0o344113330134241410122134310434414240433122340433414340131343310)])
    (CycleCode.dead_cons dead986 <|
      CycleCode.dead_cons dead991 <|
      CycleCode.dead_cons dead1270 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2567 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2606 <|
      CycleCode.dead_cons dead2621 <|
      CycleCode.dead_cons dead2622 <|
      CycleCode.dead_cons dead2643 <|
      CycleCode.dead_cons dead2647 <|
      CycleCode.dead_cons dead2649 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
