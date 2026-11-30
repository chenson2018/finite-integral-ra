/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0707.Base

/-!
# The refutation of $707_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA707

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o334210040331100440423003430310021240200114120, 0, 1, 1, 4, [], []⟩,
   ⟨6, 0o344210040431100330314003440310021140200113120, 0, 1, 1, 4, [], []⟩,
   ⟨6, 0o213440020422100130231004220310032440200311120, 0, 1, 1, 4, [], []⟩,
   ⟨6, 0o112330010442100130314002340310042140200413120, 0, 1, 1, 4, [], []⟩,
   ⟨6, 0o342210040321100340231002220310021440200111120, 0, 1, 1, 4, [], []⟩,
   ⟨6, 0o243310020421100330311004240210041120200111120, 0, 1, 1, 4, [], []⟩]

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

end RACatalog.S2N1.RA707
