/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part71

/-!
# The refutation of $2820_{3013}$, part 72
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 72. -/
def lemmas72 : List CycleCode.ChunkLemma :=
  [⟨2, 0o100000010, 0, 1, 1, 4, [0o00200000210], [0]⟩]

/-- The networks of the lemmas of part 72 are well formed and occur in no representation. -/
theorem dead72 : ∀ p ∈ lemmas72.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas71.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(3, 0o410000040100000110)])
    (CycleCode.dead_cons dead71 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
