/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base

/-!
# The refutation of $1803_{3013}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o344140030442300440243004420210012420300433130, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o224340020423400240432004240320033330100442210, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o241430020442300440223001420430042240300333330, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o224340020423400240432004240320033330300442230, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o443140040342200430422003440410012240400422140, 0, 1, 3, 4, [], []⟩,
   ⟨6, 0o443140040334200430342003330410014440200422120, 0, 1, 3, 2, [], []⟩]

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

end RACatalog.S4N0.RA1803
