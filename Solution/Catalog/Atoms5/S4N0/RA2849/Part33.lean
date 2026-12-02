/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2849.Base
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part24

/-!
# The refutation of $2849_{3013}$, part 33
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2849

open Cslib.RelationAlgebra

/-- The lemmas of part 33. -/
def lemmas33 : List CycleCode.ChunkLemma :=
  [⟨7, 0o322431030134140210212202320122044110220312220301422230, 0, 1, 2, 4, [0o00206241705,
    0o10406274105, 0o20206214705], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 33 are well formed and occur in no representation. -/
theorem dead33 : ∀ p ∈ lemmas33.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas24.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 94), (0, 93), (0, 95)])
    (imports :=
      [(7, 0o423113040121240210212103220431011140240122320403411440),
       (7, 0o422313040112240210142402110221032420310122230403441140),
       (7, 0o432413040211240320243102120121041410240123220403411440)])
    (CycleCode.dead_cons dead24 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2849
