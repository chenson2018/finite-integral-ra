/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0707.Base
public import Solution.Catalog.Atoms5.S2N1.RA0707.Part10

/-!
# The refutation of $707_{1316}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA707

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨4, 0o122000010110000210400002130, 0, 1, 4, 4, [0o00300024103, 0o10100031042, 0o20100021043],
    [0, 1, 2]⟩,
   ⟨4, 0o133000010110000410200004120, 0, 1, 1, 4, [0o30300024310, 0o40100003142, 0o50300024310],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)])
    (imports :=
      [(5, 0o111100010432000130420001430200012220), (5, 0o221100020431000230410001430200011120),
       (5, 0o112100010432000130420002430200012220), (5, 0o211100020141000110330001340200011420),
       (5, 0o421100030341000240310001340200011120), (5, 0o411100030141000110330001340200011420)])
    (CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA707
