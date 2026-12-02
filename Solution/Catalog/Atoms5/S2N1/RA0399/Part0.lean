/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0399.Base

/-!
# The refutation of $399_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA399

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o212340020213400120231002120310044440200331120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o212340020213400120231002120310044440100331110, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o222430020114300210413002130420033130100444210, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o344430040224300320143003210430033330100444410, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o241340020413400330324001140310044240200333120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o331420040214300420143001110430033330200244420, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o423340030413400230324004140310044240200333120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o132430010324300440413002230420033130200444220, 0, 1, 3, 3, [], []⟩]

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

end RACatalog.S2N1.RA399
