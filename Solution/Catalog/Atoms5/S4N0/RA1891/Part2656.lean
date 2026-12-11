/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2655
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2656
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2656. -/
def lemmas2656 : List CycleCode.ChunkLemma :=
  [⟨8, 0o413344340341231130143223410143131410444423440334323430131214310, 0, 1, 4, 3,
    [0x01400082701, 0x10200027801, 0x00400083710, 0x20100043082, 0x30100070183], [0, 1, 2, 1, 2,
    3, 3, 4]⟩,
   ⟨4, 0o143000010330000430100003310, 0, 1, 4, 3, [0x21200023410, 0x41200023410, 0x10300024310,
    0x01200032410, 0x31400040132], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 2656 are well formed and occur in no representation. -/
theorem dead2656 : ∀ p ∈ lemmas2656.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2613.map (fun l => (l.n, l.code)),
       lemmas2655.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 4), (2, 6), (0, 5), (4, 1), (1, 0)])
    (imports :=
      [(5, 0o143400010344000430430003440100044310), (5, 0o413300040134000110430003340100034310),
       (5, 0o114400010434000140430004340100044310), (5, 0o343300030144000410340003430100034410),
       (5, 0o114400010334000130430004340100044310)])
    (CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2613 <|
      CycleCode.dead_cons dead2655 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
