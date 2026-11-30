/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0803.Base
public import Solution.Catalog.Atoms5.S2N1.RA0803.Part4

/-!
# The refutation of $803_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA803

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨3, 0o320000040100000210, 0, 1, 3, 4, [0o00100002031, 0o10100001032], [0, 1]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o213000020310000140400004130), (4, 0o134000010320000440400003230)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA803
