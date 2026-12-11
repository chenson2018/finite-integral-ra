/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1303
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1423
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2343
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2542
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2546
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2553
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2554
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2554. -/
def lemmas2554 : List CycleCode.ChunkLemma :=
  [⟨8, 0o323414130344143230342113430321444430214112220124411110313144230, 0, 1, 3, 1,
    [0x01503872614, 0x10300438710, 0x20400584312, 0x30678306514, 0x41305378641, 0x20500835412],
    [0, 1, 2, 2, 3, 4, 5, 5, 5, 5]⟩,
   ⟨8, 0o342321130324314430244142220211234420343234130411111440314423130, 0, 1, 3, 1,
    [0x50203612845, 0x20400786514, 0x30628503716, 0x20500857614, 0x41307528361, 0x10300658210],
    [0, 1, 2, 3, 3, 4, 5, 3, 3, 1]⟩,
   ⟨8, 0o432331340324413330244342220221234420211344220311131130433421140, 0, 1, 4, 1,
    [0x31628705316, 0x20300678314, 0x20300638714, 0x60356018247, 0x40303728561, 0x11300678210],
    [0, 1, 2, 3, 2, 4, 1, 2, 5, 2]⟩]

/-- The networks of the lemmas of part 2554 are well formed and occur in no representation. -/
theorem dead2554 : ∀ p ∈ lemmas2554.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1303.map (fun l => (l.n, l.code)),
       lemmas1423.map (fun l => (l.n, l.code)),
       lemmas2343.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2542.map (fun l => (l.n, l.code)),
       lemmas2546.map (fun l => (l.n, l.code)),
       lemmas2553.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (3, 0), (0, 15), (4, 10), (6, 0), (1, 15), (2, 28)])
    (imports :=
      [(8, 0o341244330432314440121131310143422210112431410334113130134342310),
       (6, 0o343140030341400430313003430410011140300443130),
       (6, 0o434120040431200340312004330120011110100222210),
       (8, 0o141324310431213440444131340313431430344224130134113410133344310),
       (8, 0o131443410322441330333411230244342320141443410333444430141131310),
       (8, 0o343132430443124440134233410411113340114314110232221120244314320),
       (8, 0o343142330313424430441233140131113410124441310232221220234314320)])
    (CycleCode.dead_cons dead1303 <|
      CycleCode.dead_cons dead1423 <|
      CycleCode.dead_cons dead2343 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2542 <|
      CycleCode.dead_cons dead2546 <|
      CycleCode.dead_cons dead2553 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
