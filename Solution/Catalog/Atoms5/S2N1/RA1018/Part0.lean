/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1018.Base

/-!
# The refutation of $1018_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1018

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o314320040142100110144003310110042310400213130, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o311230040334200140441001430410023330100421110, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o443240030431200330144004410110021310400323130, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o313440040332400140432004430110032410400332130, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o313240040343200140133004310110024410400324130, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o444430030342300340432003330310032440100442110, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o114410010312400140112003110410032130400132130, 0, 1, 3, 4, [], []⟩,
   ⟨6, 0o331340040432400430342001440410042330100332110, 0, 1, 3, 1, [], []⟩,
   ⟨6, 0o344230040444200330441003330410023330400421130, 0, 1, 3, 4, [], []⟩]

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

end RACatalog.S2N1.RA1018
