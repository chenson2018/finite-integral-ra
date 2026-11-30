/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1874.Base

/-!
# The refutation of $1874_{3013}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1874

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o331220030423300340433001240330023330300233330, 0, 1, 2, 3, [], []⟩,
   ⟨6, 0o341220030323300430344001230330023430300234330, 0, 1, 2, 3, [], []⟩,
   ⟨6, 0o421210040234300220343001330430024440300133330, 0, 1, 3, 2, [], []⟩,
   ⟨6, 0o422210040424300240434002240430024340300134330, 0, 1, 3, 2, [], []⟩,
   ⟨6, 0o422220040244400220444002440330024430400244340, 0, 1, 2, 4, [], []⟩,
   ⟨6, 0o411210040324300130343001230430024440300133330, 0, 1, 3, 2, [], []⟩,
   ⟨6, 0o421210040424300240434001240430024340300134330, 0, 1, 3, 2, [], []⟩,
   ⟨6, 0o421220040424400240433001240440024340400243440, 0, 1, 2, 4, [], []⟩]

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

end RACatalog.S4N0.RA1874
