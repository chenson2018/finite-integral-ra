/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2630.Base

/-!
# The refutation of $2630_{3013}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2630

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨7, 0o232132020124420310122402210142014210240342420302242430, 0, 1, 3, 3, [], []⟩,
   ⟨7, 0o212323020124240110124202210124034210420224240303424230, 0, 1, 3, 3, [], []⟩,
   ⟨7, 0o232112020324420330322102230342014230210142420402212140, 0, 1, 4, 1, [], []⟩,
   ⟨7, 0o213223020142240110213203420132022110240223320103422410, 0, 1, 3, 4, [], []⟩,
   ⟨7, 0o321232030124240210124201210124024210420324240102424210, 0, 1, 3, 3, [], []⟩,
   ⟨7, 0o212323020421240140123202210124031210320223230103424210, 0, 1, 3, 4, [], []⟩,
   ⟨7, 0o232132020124420310122402210142014210240342420102242410, 0, 1, 3, 3, [], []⟩,
   ⟨7, 0o321212030324210230324201230321024230420124240402121240, 0, 1, 4, 1, [], []⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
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

end RACatalog.S4N0.RA2630
