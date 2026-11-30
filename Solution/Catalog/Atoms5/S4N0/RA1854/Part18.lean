/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1854.Base
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part17

/-!
# The refutation of $1854_{3013}$, part 18
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1854

open Cslib.RelationAlgebra

/-- The lemmas of part 18. -/
def lemmas18 : List CycleCode.ChunkLemma :=
  [⟨5, 0o431300040321000330210001220100031110, 0, 1, 4, 4, [0o00100432150, 0o10100432150], [0,
    1]⟩,
   ⟨5, 0o434400040344000330440004440400044440, 0, 1, 1, 2, [0o20000214305, 0o30000124305], [0,
    1]⟩]

/-- The networks of the lemmas of part 18 are well formed and occur in no representation. -/
theorem dead18 : ∀ p ∈ lemmas18.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas17.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 10), (0, 11)])
    (imports :=
      [(6, 0o431330040324100330241001220410034440400311140),
       (6, 0o431430040324100330241001220410044440400311140),
       (6, 0o433420040444200340442003440420044440100222210),
       (6, 0o444420040334400430444004340440044440100244410)])
    (CycleCode.dead_cons dead17 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1854
