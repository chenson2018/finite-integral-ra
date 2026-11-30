/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0722.Base
public import Solution.Catalog.Atoms5.S2N1.RA0722.Part4

/-!
# The refutation of $722_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA722

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010110000110400001130, 0, 1, 2, 1, [0o00100031240, 0o10100031042, 0o10100021043],
    [0, 1, 2]⟩,
   ⟨4, 0o341000040110000310100001110, 0, 1, 2, 3, [0o20100023041, 0o30100032041, 0o40300014032],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)])
    (imports :=
      [(5, 0o113100010114000110310004140200013120), (5, 0o114100010411000130210003120400011130),
       (5, 0o412100030134000110210002420300013140), (5, 0o313400040131000110210004420300031140),
       (5, 0o413100030234000120110004410300013140)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA722
