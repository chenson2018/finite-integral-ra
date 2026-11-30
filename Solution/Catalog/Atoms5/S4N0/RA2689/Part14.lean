/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2689.Base
public import Solution.Catalog.Atoms5.S4N0.RA2689.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2689.Part13

/-!
# The refutation of $2689_{3013}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2689

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨3, 0o310000030100000110, 0, 1, 1, 4, [0o00200000312, 0o10100002130], [0, 1]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0)])
    (imports :=
      [(4, 0o111000010420000140300001230), (4, 0o341000030410000440100001110)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2689
