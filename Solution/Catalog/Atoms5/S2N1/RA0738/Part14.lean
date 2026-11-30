/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part11
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part13

/-!
# The refutation of $738_{1316}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨4, 0o244000020440000330100003310, 0, 1, 3, 3, [0o00300034210, 0o10400041032], [0, 1]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas11.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0)])
    (imports :=
      [(5, 0o324400040434000230440003430100033310), (5, 0o343300040133000310330004440200044420)])
    (CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
