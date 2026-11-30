/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1251.Base

/-!
# The refutation of $1251_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1251

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o132420010324200440223002220130033210200224420, 0, 1, 2, 1, [], []⟩,
   ⟨6, 0o232110020132200410132002410320012440400122230, 0, 1, 4, 2, [], []⟩,
   ⟨6, 0o232110020132200410123002410230012220400124430, 0, 1, 2, 3, [], []⟩,
   ⟨6, 0o232120020232100420213002420310012140400214130, 0, 1, 2, 2, [], []⟩,
   ⟨6, 0o223140020312200240132004110320012440400322230, 0, 1, 4, 2, [], []⟩,
   ⟨6, 0o223140020312200240132004110320012440300322240, 0, 1, 4, 2, [], []⟩,
   ⟨6, 0o213420020321100140123004210230031220400214430, 0, 1, 2, 3, [], []⟩,
   ⟨6, 0o212320020212300120213002120310042140400244130, 0, 1, 2, 2, [], []⟩,
   ⟨6, 0o232110020312200440132002110320012440300122240, 0, 1, 4, 2, [], []⟩,
   ⟨6, 0o232120020212300420213002120310012140400244130, 0, 1, 2, 2, [], []⟩,
   ⟨6, 0o232140020312200440132002110320012440400322230, 0, 1, 4, 2, [], []⟩,
   ⟨6, 0o232140020312200440132002110320012440300322240, 0, 1, 4, 2, [], []⟩,
   ⟨6, 0o231420020321100440123001210230031220400214430, 0, 1, 2, 3, [], []⟩,
   ⟨6, 0o132240010324200440232002220310023440200322120, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o132440010322400440232002220310032440200332120, 0, 1, 1, 2, [], []⟩]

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

end RACatalog.S2N1.RA1251
