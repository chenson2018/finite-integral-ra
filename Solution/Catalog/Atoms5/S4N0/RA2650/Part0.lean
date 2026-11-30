/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2650.Base

/-!
# The refutation of $2650_{3013}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2650

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o421440040112400210141001110310042430300441130, 0, 1, 2, 4, [], []⟩,
   ⟨6, 0o324430030414100240141004110310044430200311120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o343440030411100440132003110210041320400412140, 0, 1, 4, 3, [], []⟩,
   ⟨6, 0o421340040331300230141001310310031430200431120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o423430040312100230343003130410042440100313110, 0, 1, 2, 4, [], []⟩,
   ⟨6, 0o413240040124300110333003230110024310100433110, 0, 1, 2, 4, [], []⟩]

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

end RACatalog.S4N0.RA2650
