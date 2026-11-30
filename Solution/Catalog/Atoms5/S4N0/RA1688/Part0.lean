/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1688.Base

/-!
# The refutation of $1688_{3013}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1688

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o422440040422200240222002220220042220300422230, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o424440040422200240222004220220042220300422230, 0, 1, 1, 2, [], []⟩,
   ⟨6, 0o344210030411200440321004130210021220400121140, 0, 1, 2, 2, [], []⟩,
   ⟨6, 0o243110020213300420422003140220013220200132220, 0, 1, 2, 3, [], []⟩,
   ⟨6, 0o324210030242100220133004410230022320100113310, 0, 1, 4, 2, [], []⟩,
   ⟨6, 0o143220010213300420422003140220023220200232220, 0, 1, 2, 3, [], []⟩]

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

end RACatalog.S4N0.RA1688
