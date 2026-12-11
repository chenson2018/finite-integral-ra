/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2499
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2600
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2608
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2617
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2634
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2640
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2648
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2649
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2649. -/
def lemmas2649 : List CycleCode.ChunkLemma :=
  [⟨8, 0o313344130414143140322333130134134210133412310134434310113313310, 0, 1, 2, 3,
    [0x00110754386, 0x10517825364, 0x21306148735, 0x30110437586, 0x40035014768, 0x50361348705,
    0x60570846512, 0x70300078564, 0x80446187503], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩]

/-- The networks of the lemmas of part 2649 are well formed and occur in no representation. -/
theorem dead2649 : ∀ p ∈ lemmas2649.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas2499.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2600.map (fun l => (l.n, l.code)),
       lemmas2608.map (fun l => (l.n, l.code)),
       lemmas2617.map (fun l => (l.n, l.code)),
       lemmas2634.map (fun l => (l.n, l.code)),
       lemmas2640.map (fun l => (l.n, l.code)),
       lemmas2648.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 10), (0, 18), (6, 1), (4, 27), (5, 6), (6, 7), (3, 5), (1, 6), (7, 0)])
    (imports :=
      [(8, 0o143433410131323410133433310321441330131333210143241310143341410),
       (8, 0o431334440441333340211331420211331120243331120414331440143333110),
       (8, 0o411214440311433130343441130441421440112143410414341140243442120),
       (8, 0o143433410131323410133313310321441330143333210243231420143143410),
       (8, 0o233134220333142330111323310444313140313311430314434130122233110),
       (8, 0o441133440343413430113321410431313140321343330113131210343231130),
       (8, 0o143314410213313420411333140134333110441131340324134430143331210),
       (5, 0o413300040134000110430003340100034310),
       (8, 0o144331110413434440343134130312233430113343110321312130314323230)])
    (CycleCode.dead_cons dead2499 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2600 <|
      CycleCode.dead_cons dead2608 <|
      CycleCode.dead_cons dead2617 <|
      CycleCode.dead_cons dead2634 <|
      CycleCode.dead_cons dead2640 <|
      CycleCode.dead_cons dead2648 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
