/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2630.Base

/-!
# The refutation of $2630_{3013}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2630

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o333240030114400310144003110320024430300444230, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o313340030133400110132003310210033320400442140, 0, 1, 1, 4, [], []⟩,
   ⟨6, 0o333240030314400330144003110320024430100444210, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o331210030114400310144001110420024440100144210, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o144240010333200430111004310110023110300421130, 0, 1, 1, 4, [], []⟩,
   ⟨6, 0o313440030134400110142003310210044420400442140, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o333240030114400310144003110320024430100444210, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o443420040113300410133003110210043320100233110, 0, 1, 4, 3, [], []⟩]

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

end RACatalog.S4N0.RA2630
