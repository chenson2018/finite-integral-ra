/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1889.Base

/-!
# The refutation of $1889_{3013}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1889

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o432110040324100330241002220410014440200111120, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o432110040324100330241002220410014440300111130, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o432110040324100330241002220410014440400111140, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o144320010443200440132004410320033330200222220, 0, 1, 4, 4, [], []⟩]

/-- The networks of the lemmas of part 0 are well formed and occur in no representation. -/
theorem dead0 : ∀ p ∈ lemmas0.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [])
    (refs :=
      [])
    (imports :=
      [])
    (CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1889
