/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part6
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part43
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part46
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part48

/-!
# The refutation of $758_{1316}$, part 49
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 49. -/
def lemmas49 : List CycleCode.ChunkLemma :=
  [⟨5, 0o334100040231000420320003440100011210, 0, 1, 4, 4, [0o01400053140, 0o10100421053,
    0o21100013450, 0o31100432051, 0o41100034051, 0o21100041350, 0o51400051430, 0o61400050143,
    0o71400051430, 0o01400051430, 0o101100014352, 0o111100432051], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
    10, 11, 4, 5, 6]⟩]

/-- The networks of the lemmas of part 49 are well formed and occur in no representation. -/
theorem dead49 : ∀ p ∈ lemmas49.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas46.map (fun l => (l.n, l.code)),
       lemmas48.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (6, 1), (4, 2), (0, 29), (3, 0), (4, 1), (5, 0), (4, 0), (6, 0), (1, 10)])
    (imports :=
      [(5, 0o331400040431000430410001430100031110),
       (6, 0o341330040321200340134001210410041430400423130),
       (5, 0o344100040341000340310003340400011130),
       (6, 0o441130030213400320214001120310014140300433140),
       (5, 0o313400040123000110310004240300034140), (5, 0o344400040431000330410003430100031110),
       (5, 0o431100030111000410430001130400011430), (5, 0o321400040431000230410001430100031110),
       (6, 0o111320010434300130434001430120043410400243230),
       (6, 0o441130030213400320234001120310014440300433140)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead46 <|
      CycleCode.dead_cons dead48 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
