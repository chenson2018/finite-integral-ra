/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2853.Base
public import Solution.Catalog.Atoms5.S4N0.RA2853.Part3

/-!
# The refutation of $2853_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2853

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o322100030414000240310002130200014120, 0, 1, 3, 3, [0o00500502314], [0]⟩,
   ⟨5, 0o341200030421000440310001230200021120, 0, 1, 3, 3, [0o10500512340], [0]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 3), (0, 15)])
    (imports :=
      [(6, 0o324320030142100210432004440130032310200212320),
       (6, 0o324430030321200230441004240310041430200321120)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2853
