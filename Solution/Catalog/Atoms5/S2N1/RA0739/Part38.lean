/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part37

/-!
# The refutation of $739_{1316}$, part 38
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 38. -/
def lemmas38 : List CycleCode.ChunkLemma :=
  [⟨4, 0o244000020440000330100003310, 0, 1, 3, 3, [0o00400041032, 0o10400041032], [0, 1]⟩]

/-- The networks of the lemmas of part 38 are well formed and occur in no representation. -/
theorem dead38 : ∀ p ∈ lemmas38.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas37.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (0, 3)])
    (imports :=
      [(5, 0o344400040133000310330003440200034420), (5, 0o343300040133000310330004440200044420)])
    (CycleCode.dead_cons dead37 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
