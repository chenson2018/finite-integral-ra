/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0694.Base

/-!
# The refutation of $694_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA694

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o431210030321100440213001220130021110100114410, 0, 1, 4, 2, [], []⟩,
   ⟨6, 0o331210040411100430242001120420021330100112210, 0, 1, 2, 3, [], []⟩,
   ⟨6, 0o343210040441100330414004330420021130100113210, 0, 1, 2, 3, [], []⟩,
   ⟨6, 0o224340020311100240232003120320041440100312210, 0, 1, 2, 4, [], []⟩,
   ⟨6, 0o221430020331100240423001430310031240100414110, 0, 1, 2, 3, [], []⟩,
   ⟨6, 0o222340020431100230424002430320041240100313210, 0, 1, 2, 4, [], []⟩]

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

end RACatalog.S2N1.RA694
