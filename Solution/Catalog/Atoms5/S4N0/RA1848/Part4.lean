/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1848.Base
public import Solution.Catalog.Atoms5.S4N0.RA1848.Part3

/-!
# The refutation of $1848_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1848

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o434000040430000340400004340, 0, 1, 3, 3, [0o00200020431, 0o00200031420], [0, 1]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1)])
    (imports :=
      [(5, 0o314400030344000130430004440300044330)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1848
