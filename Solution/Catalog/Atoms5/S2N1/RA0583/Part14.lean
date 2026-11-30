/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0583.Base
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part13

/-!
# The refutation of $583_{1316}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA583

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨4, 0o122000010220000220100002210, 0, 1, 2, 3, [0o00000031204, 0o10400043210], [0, 1]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 2)])
    (imports :=
      [(5, 0o212100020214000120210002120200013120), (5, 0o333200040122000410220004220100022210)])
    (CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA583
