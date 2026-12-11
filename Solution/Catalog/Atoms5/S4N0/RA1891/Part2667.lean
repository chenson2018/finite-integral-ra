/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2666

/-!
# The refutation of $1891_{3013}$, part 2667
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2667. -/
def lemmas2667 : List CycleCode.ChunkLemma :=
  [⟨2, 0o100000010, 0, 1, 3, 3, [0o01200000210], [0]⟩]

/-- The networks of the lemmas of part 2667 are well formed and occur in no representation. -/
theorem dead2667 : ∀ p ∈ lemmas2667.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2666.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(3, 0o440000040100000410)])
    (CycleCode.dead_cons dead2666 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
